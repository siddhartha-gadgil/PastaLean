import PastaLean.PyAPI.PyPanic
import PastaLean.Imports
import PastaLean.PyAPI.Core
import PastaLean.PyAPI.CommonProtocols.Iterable
import PastaLean.PyAPI.UnicodeProps

namespace PastaLean

/-- Python's whitespace set for `str.split()`/`strip()`/`isspace()`: the 29 code points CPython
treats as whitespace, which are the ASCII blanks, the file and record separators U+001C to U+001F,
NEL, NBSP, OGHAM SPACE MARK, the EN QUAD to HAIR SPACE run U+2000 to U+200A, the line and paragraph
separators, NARROW NO-BREAK SPACE, MEDIUM MATHEMATICAL SPACE and IDEOGRAPHIC SPACE. The zero-width
and format characters U+200B, U+00AD and U+FEFF are not whitespace, as in CPython, so a
`str.split()` on `"a\xa0b"` (a non-breaking space) drops it while one on `"a\u200bb"` does not. -/
private def isPyWhitespace (c : Char) : Bool :=
  c = ' ' || c = '\t' || c = '\n' || c = '\r'
    || c.val == 0x0b || c.val == 0x0c || c.val == 0x1c || c.val == 0x1d
    || c.val == 0x1e || c.val == 0x1f || c.val == 0x85 || c.val == 0xa0
    || c.val == 0x1680 || (0x2000 ≤ c.val && c.val ≤ 0x200a)
    || c.val == 0x2028 || c.val == 0x2029 || c.val == 0x202f || c.val == 0x205f
    || c.val == 0x3000

/-- Helper used by `strip` to remove matching characters from the left. -/
private def stripLeftBy (p : Char → Bool) : List Char → List Char
  | c :: cs =>
      if p c then
        stripLeftBy p cs
      else
        c :: cs
  | [] => []

/-- Helper used by `strip` to remove matching characters from both ends. -/
private def stripBy (p : Char → Bool) (s : String) : String :=
  let leftTrimmed := stripLeftBy p s.toList
  let rightTrimmedRev := stripLeftBy p leftTrimmed.reverse
  String.ofList rightTrimmedRev.reverse

/--
Python-style `split()` with no explicit separator.

This collapses repeated whitespace and discards empty chunks, which matches the usual
Python behavior more closely than `splitOn " "`.
-/
private def splitOnPyWhitespace (s : String) : List String :=
  let rec go (rest : List Char) (currentRev : List Char) (accRev : List String) : List String :=
    match rest with
    | [] =>
        let accRev :=
          if currentRev.isEmpty then
            accRev
          else
            String.ofList currentRev.reverse :: accRev
        accRev.reverse
    | c :: cs =>
        if isPyWhitespace c then
          let accRev :=
            if currentRev.isEmpty then
              accRev
            else
              String.ofList currentRev.reverse :: accRev
          go cs [] accRev
        else
          go cs (c :: currentRev) accRev
  go s.toList [] []

/--
Elements accepted by Python-style `str.join`.

Python requires the iterable items to behave like strings. We support the two common
runtime cases here:
- `List String`-style inputs join directly
- a `String` input iterates by `Char`, and each character becomes a one-character string
-/
class PyStringJoin (α : Type) where
  toJoinString : α → String

/-- Strings already have the right representation for `str.join`. -/
instance : PyStringJoin String where
  toJoinString := id

/-- Joining over a string should treat each character as a one-character string. -/
instance : PyStringJoin Char where
  toJoinString c := String.singleton c

/-- Joining a nullable-string sequence (elements typed `Optional[str]` by inference): a `none`
contributes the empty string. -/
instance : PyStringJoin (Option String) where
  toJoinString := (·.getD "")

/--
Concrete string implementation for Python `join`.

Python `str.join` takes any iterable whose items behave like strings. In Lean, that means
the argument is any `α` with a `PyIterable α β` instance, together with a way to convert
each iterated item into the joined string fragment.
-/
def pyStringJoin {α β : Type} [PyIterable α β] [PyStringJoin β] (sep : String) (xs : α) : String :=
  String.intercalate sep <| (pyIter xs).map PyStringJoin.toJoinString

/-- Public runtime surface for Python `join`. -/
def pyJoin {α β : Type} [PyIterable α β] [PyStringJoin β] (sep : String) (xs : α) : String :=
  pyStringJoin sep xs

/-- Concrete string implementation for Python `replace`. -/
def pyStringReplace : String → (old : String) → (new : String) → String
  | s, old, new => s.replace old new

/-- Pad `s` to `width` with `fill`, honouring alignment (`<` left, `>` right, `^` centre). -/
private partial def pyStrFormatGo (argv : Array String) : List Char → Nat → String → String
  | [], _, acc => acc
  | '{' :: '{' :: rest, next, acc => pyStrFormatGo argv rest next (acc ++ "{")
  | '}' :: '}' :: rest, next, acc => pyStrFormatGo argv rest next (acc ++ "}")
  | '{' :: rest, next, acc =>
      let field := rest.takeWhile (· != '}')
      let rest := (rest.dropWhile (· != '}')).drop 1
      let (idxStr, spec) :=
        match (String.ofList field).splitOn ":" with
        | [i] => (i, "")
        | i :: s => (i, String.intercalate ":" s)
        | [] => ("", "")
      let (i, next) := match idxStr.toNat? with
        | some k => (k, next)
        | none => (next, next + 1)
      pyStrFormatGo argv rest next (acc ++ pyFmtApply spec (argv[i]?.getD ""))
  | c :: rest, next, acc => pyStrFormatGo argv rest next (acc.push c)

/-- Python `str.format`. Replaces each `{...}` placeholder with an (already-stringified) argument:
`{}` / `{:spec}` consume positionally, `{n}` / `{n:spec}` index explicitly. `{{`/`}}` are literal
braces. `spec` supports fill/align/zero-pad/width (`"{:02d}".format(7) = "07"`); the type char and
precision are ignored since the argument is pre-rendered. -/
def pyStrFormat (fmt : String) (args : List String) : String :=
  pyStrFormatGo args.toArray fmt.toList 0 ""

/-- Python `str.zfill(width)`: left-pad with `'0'` to `width`, keeping any leading sign first
(`"42".zfill(5) = "00042"`, `"-42".zfill(5) = "-0042"`). -/
def pyStringZfill (s : String) (width : Int) : String :=
  let w := width.toNat
  if s.length ≥ w then s
  else
    let zeros := String.ofList (List.replicate (w - s.length) '0')
    match s.toList with
    | '-' :: rest => "-" ++ zeros ++ String.ofList rest
    | '+' :: rest => "+" ++ zeros ++ String.ofList rest
    | _ => zeros ++ s

/-- The `chars` value that stands for "no argument was given", so that `strip` falls back to the
whitespace set. An explicit `" "` is an ordinary character set naming the space, exactly as in
CPython. This mirrors `splitNoSepSentinel`, which `str.split` uses for the same reason. -/
def stripNoCharsSentinel : String := "\x00\x00PASTA_STRIP_WS\x00\x00"

/-- Python `str.expandtabs(tabsize=8)`: every tab is replaced by spaces up to the next multiple of
`tabsize`, and is dropped when `tabsize` is zero or negative. A newline or carriage return resets
the column; every other character advances it by one. -/
def pyStringExpandtabs (s : String) (tabsize : Int := 8) : String :=
  let rec go : List Char → Nat → List Char → List Char
    | [], _, accRev => accRev
    | '\t' :: rest, col, accRev =>
        if tabsize ≤ 0 then go rest col accRev
        else
          let t := tabsize.toNat
          let pad := t - col % t
          go rest (col + pad) (List.replicate pad ' ' ++ accRev)
    | c :: rest, col, accRev =>
        let col' := if c = '\n' || c = '\r' then 0 else col + 1
        go rest col' (c :: accRev)
  String.ofList (go s.toList 0 []).reverse

/--
Concrete string implementation for Python `strip`.

When `chars` is omitted, Python strips surrounding whitespace. When `chars` is given,
Python treats it as a set of characters to trim from both ends.
-/
def pyStringStrip : String → (chars : String := stripNoCharsSentinel) → String
  | s, chars =>
      if chars = stripNoCharsSentinel then
        stripBy isPyWhitespace s
      else
        let stripCharSet := chars.toList
        stripBy (fun c => stripCharSet.contains c) s

/-- Python `lstrip`: drop leading whitespace, or leading characters from `chars`. -/
def pyStringLstrip : String → (chars : String := stripNoCharsSentinel) → String
  | s, chars =>
      let p := if chars = stripNoCharsSentinel then isPyWhitespace
               else (fun c => chars.toList.contains c)
      String.ofList (stripLeftBy p s.toList)

/-- Python `rstrip`: drop trailing whitespace, or trailing characters from `chars`. -/
def pyStringRstrip : String → (chars : String := stripNoCharsSentinel) → String
  | s, chars =>
      let p := if chars = stripNoCharsSentinel then isPyWhitespace
               else (fun c => chars.toList.contains c)
      String.ofList (stripLeftBy p s.toList.reverse).reverse

/-- Clamp a Python slice bound (negative counts from the end) into `[0, n]`. -/
private def pyClampIdx (n : Nat) (i : Int) : Nat :=
  if i < 0 then (max 0 ((n : Int) + i)).toNat else min i.toNat n

/-- Char positions `i` in `[start, stop)` where `s[i:i+len(sub)]` matches `sub` (all char-indexed, so
`start`/`stop` are Python char bounds). Shared by `find`/`rfind`. -/
private def pyMatchPositions (s sub : String) (start stop : Int) : List Nat :=
  let cs := s.toList; let subL := sub.toList
  let n := cs.length; let m := subL.length
  let lo := pyClampIdx n start; let hi := pyClampIdx n stop
  (List.range (n + 1)).filter (fun i => lo ≤ i ∧ i + m ≤ hi ∧ (cs.drop i).take m == subL)

/-- Python `str.find(sub, start=0, stop=len)`: index of the FIRST occurrence of `sub` within
`s[start:stop]` (char-indexed), or `-1`. -/
def pyStringFind (s sub : String) (start : Int := 0) (stop : Int := (s.length : Int)) : Int :=
  match (pyMatchPositions s sub start stop).head? with
  | some i => Int.ofNat i
  | none => -1

/-- Python `str.rfind(sub, start=0, stop=len)`: index of the LAST occurrence, or `-1`. -/
def pyStringRfind (s sub : String) (start : Int := 0) (stop : Int := (s.length : Int)) : Int :=
  match (pyMatchPositions s sub start stop).getLast? with
  | some i => Int.ofNat i
  | none => -1

/--
Concrete string implementation for Python `index`.

Raises at runtime when the substring is missing, matching Python's `str.index`.
-/
def pyStringIndex (s sub : String) (start : Int := 0) (stop : Int := (s.length : Int)) : Int :=
  match (pyMatchPositions s sub start stop).head? with
  | some i => Int.ofNat i
  | none => PastaLean.pyPanic "ValueError: substring not found"

/-- Concrete string implementation for Python `startswith`. Python's optional `start`/`end` restrict
the check to the slice `s[start:end]` (`s.startswith(pfx, i)` / `s.startswith(pfx, i, j)`). -/
def pyStringStartswith (s : String) (pfx : String)
    (start : Option Int := none) (stop : Option Int := none) : Bool :=
  match start, stop with
  | none, none => s.startsWith pfx
  | _, _ => (pyStringSlice s start stop).startsWith pfx

/-- Concrete string implementation for Python `endswith`. `s.endswith(sfx, start, end)` checks the
slice `s[start:end]`. -/
def pyStringEndswith (s : String) (sfx : String)
    (start : Option Int := none) (stop : Option Int := none) : Bool :=
  match start, stop with
  | none, none => s.endsWith sfx
  | _, _ => (pyStringSlice s start stop).endsWith sfx

/-- Whether the nearest character of `cs` that is not case-ignorable is cased. The final-sigma rule
asks this of the characters on each side of a capital sigma. -/
private def pyCasedBeyondIgnorable (cs : List Char) : Bool :=
  match cs.dropWhile pyCharIsCaseIgnorable with
  | [] => false
  | d :: _ => pyCharIsCased d

/-- Python's `lower` of `c`, given its neighbours `before` (nearest first) and `rest`. Only a capital
sigma depends on them: at the end of a word it becomes a final sigma (U+03C2). -/
private def pyLowerCharIn (before rest : List Char) (c : Char) : List Char :=
  if c.val == 0x3a3 && pyCasedBeyondIgnorable before && !(pyCasedBeyondIgnorable rest) then
    [Char.ofNat 0x3c2]
  else pyCharLowerChars c

/-- Lowercase a list of characters in order, given what precedes it (`before`, nearest first). `acc`
is the result so far, reversed, so the walk is a loop. -/
private def pyLowerFrom (before acc : List Char) : List Char → List Char
  | [] => acc.reverse
  | c :: rest => pyLowerFrom (c :: before) ((pyLowerCharIn before rest c).reverse ++ acc) rest

/-- The characters `f` gives for each character of `s`, in order. -/
private def pyMapChars (f : Char → List Char) (s : String) : String :=
  String.ofList (s.toList.foldl (fun acc c => (f c).reverse ++ acc) []).reverse

/-- Concrete string implementation for Python `lower`. A character can map to more than one, and a
capital sigma at the end of a word becomes a final sigma. -/
def pyStringLower : String → String
  | s => String.ofList (pyLowerFrom [] [] s.toList)

/-- Concrete string implementation for Python `upper`. A character can map to up to three, so
`"ß".upper()` is `"SS"` and the result can be longer than the input. -/
def pyStringUpper : String → String
  | s => pyMapChars pyCharUpperChars s

/-- Python `capitalize`: the first character titlecased and the rest lowercased. -/
def pyStringCapitalize : String → String
  | s => match s.toList with
    | [] => ""
    -- Python lowercases the tail, unlike Lean's `String.capitalize` which leaves it unchanged.
    | c :: rest => String.ofList (pyLowerFrom [c] (pyCharTitleChars c).reverse rest)

/-- Walk a string for Python `title`: a character after a cased one is lowercased, any other is
titlecased. `acc` is the result so far, reversed. -/
private def pyTitleFrom (before : List Char) (prevCased : Bool) (acc : List Char) :
    List Char → List Char
  | [] => acc.reverse
  | c :: rest =>
    let mapped := if prevCased then pyLowerCharIn before rest c else pyCharTitleChars c
    pyTitleFrom (c :: before) (pyCharIsCased c) (mapped.reverse ++ acc) rest

/-- Python `title`: uppercase the first letter of each word, lowercase the rest. A "word" starts
after any character that is not cased (`"ab c'd" → "Ab C'D"`). -/
def pyStringTitle (s : String) : String :=
  String.ofList (pyTitleFrom [] false [] s.toList)

/-- Walk a string for Python `swapcase`: an uppercase character is lowercased and a lowercase one
uppercased. Any other, a titlecase letter included, stays as it is. -/
private def pySwapFrom (before acc : List Char) : List Char → List Char
  | [] => acc.reverse
  | c :: rest =>
    let mapped :=
      if pyCharIsUpper c then pyLowerCharIn before rest c
      else if pyCharIsLower c then pyCharUpperChars c
      else [c]
    pySwapFrom (c :: before) (mapped.reverse ++ acc) rest

/-- Python `swapcase`: lowercase becomes uppercase and vice versa. -/
def pyStringSwapcase (s : String) : String :=
  String.ofList (pySwapFrom [] [] s.toList)

/-- Python `casefold`: a lowercase fit for caseless comparison, which maps more characters than
`lower` does. -/
def pyStringCasefold : String → String
  | s => pyMapChars pyCharFoldChars s

/-- Python `removeprefix`: drop `pfx` from the front if present, else return `s` unchanged. -/
def pyStringRemovePrefix (s pfx : String) : String :=
  if pfx ≠ "" ∧ s.startsWith pfx then String.ofList (s.toList.drop pfx.length) else s

/-- Python `removesuffix`: drop `sfx` from the end if present, else return `s` unchanged. -/
def pyStringRemoveSuffix (s sfx : String) : String :=
  if sfx ≠ "" ∧ s.endsWith sfx then String.ofList (s.toList.take (s.length - sfx.length)) else s

/-- Python `rjust`: right-justify in a field of `width`, padding on the left with `fill`. -/
def pyStringRjust (s : String) (width : Int) (fill : String := " ") : String :=
  let pad := width - s.length
  let ch := fill.toList.head?.getD ' '
  if pad ≤ 0 then s else String.ofList (List.replicate pad.toNat ch) ++ s

/-- Python `ljust`: left-justify in a field of `width`, padding on the right with `fill`. -/
def pyStringLjust (s : String) (width : Int) (fill : String := " ") : String :=
  let pad := width - s.length
  let ch := fill.toList.head?.getD ' '
  if pad ≤ 0 then s else s ++ String.ofList (List.replicate pad.toNat ch)

/-- Python `center`: center in a field of `width`; the extra pad char (odd gap) goes on the right. -/
def pyStringCenter (s : String) (width : Int) (fill : String := " ") : String :=
  let pad := width - s.length
  let ch := fill.toList.head?.getD ' '
  if pad ≤ 0 then s
  else
    let left := pad.toNat / 2
    let right := pad.toNat - left
    String.ofList (List.replicate left ch) ++ s ++ String.ofList (List.replicate right ch)

/-- Sentinel default for `split()` with NO separator (Python `s.split()` / `s.split(None)`): splits on
runs of whitespace and drops empties. An EXPLICIT separator — even `" "` — splits on that literal and
keeps empties (`"a  b".split(" ") == ["a", "", "b"]`), which is different from `"a  b".split()`. The
sentinel is a control string no user would pass as a real separator. -/
def splitNoSepSentinel : String := "\x00\x00PASTA_SPLIT_WS\x00\x00"

/--
Concrete string implementation for Python `split`.

With an explicit separator, this uses `splitOn`. With no explicit separator (the sentinel default), it
uses Python-like whitespace splitting.
-/
def pyStringSplit : String → (sep : String := splitNoSepSentinel) → List String
  | s, sep =>
      if sep = splitNoSepSentinel then
        splitOnPyWhitespace s
      else
        if sep = "" then
          PastaLean.pyPanic "ValueError: empty separator"
        else
          s.splitOn sep

/-- The code points `str.splitlines` breaks at. This is not the whitespace set: U+001F and the
horizontal blanks are whitespace without being line boundaries. -/
private def isPyLineBoundary (c : Char) : Bool :=
  c = '\n' || c = '\r'
    || c.val == 0x0b || c.val == 0x0c || c.val == 0x1c || c.val == 0x1d
    || c.val == 0x1e || c.val == 0x85 || c.val == 0x2028 || c.val == 0x2029

/-- Python `str.splitlines(keepends=False)`: break at every line-boundary code point, counting
`\r\n` as one boundary, with a trailing boundary adding no empty line. Under `keepends` each line
keeps the characters it was broken at. `"a\nb\n".splitlines() == ["a", "b"]`;
`"".splitlines() == []`. -/
def pyStringSplitlines (s : String) (keepends : Bool := false) : List String :=
  let rec go : List Char → List Char → List String → List String
    | [], currentRev, accRev =>
        (if currentRev.isEmpty then accRev
         else String.ofList currentRev.reverse :: accRev).reverse
    | '\r' :: '\n' :: rest, currentRev, accRev =>
        let line := if keepends then '\n' :: '\r' :: currentRev else currentRev
        go rest [] (String.ofList line.reverse :: accRev)
    | c :: rest, currentRev, accRev =>
        if isPyLineBoundary c then
          let line := if keepends then c :: currentRev else currentRev
          go rest [] (String.ofList line.reverse :: accRev)
        else
          go rest (c :: currentRev) accRev
  go s.toList [] []

/-- Concrete string implementation for Python `splitlines()`. -/
def pyStringSplitLines : String → List String
  | s => s.splitOn "\n"

/-- Public runtime surface for Python `split`. -/
def pySplit : String → (sep : String := splitNoSepSentinel) → List String
  | s, sep => pyStringSplit s sep

/-- Public runtime surface for Python `replace`. -/
def pyReplace : String → (old : String) → (new : String) → String :=
  pyStringReplace

/-- Public runtime surface for Python `strip`. -/
def pyStrip : String → (chars : String := stripNoCharsSentinel) → String
  | s, chars => pyStringStrip s chars

def pyStringCount : String → (sub : String) → Int
   | s, "" => s.length + 1
   | s, sub => (s.splitOn sub |>.length) - 1

-- #check String.count
/-- Python `islower`: no character is uppercase or titlecase AND at least one is lowercase, so
`"".islower()` and `"123".islower()` are both `False`. -/
def pyIsLower : String → Bool
  | s =>
      !(s.toList.any fun c => pyCharIsUpper c || pyCharIsTitle c) && s.toList.any pyCharIsLower

/-- Python `isupper`: the `pyIsLower` rule with the two cases swapped. -/
def pyIsUpper : String → Bool
  | s =>
      !(s.toList.any fun c => pyCharIsLower c || pyCharIsTitle c) && s.toList.any pyCharIsUpper

-- Python's `str.isX()` predicates are all `False` on the empty string, except `isprintable`.
def pyIsAlpha : String → Bool
  | s => !s.isEmpty && s.toList.all pyCharIsAlpha

/-- Python `isdecimal`: every character is a decimal digit, the Arabic-Indic digits included. -/
def pyIsDecimal : String → Bool
  | s => !s.isEmpty && s.toList.all pyCharIsDecimal

/-- Python `isdigit`: every character is a decimal digit or another digit, such as a superscript. -/
def pyIsDigit : String → Bool
  | s => !s.isEmpty && s.toList.all pyCharIsDigit

/-- Python `isnumeric`: every character is a digit or another numeral, such as a fraction. -/
def pyIsNumeric : String → Bool
  | s => !s.isEmpty && s.toList.all pyCharIsNumeric

def pyIsAlphanum : String → Bool
  | s => !s.isEmpty && s.toList.all pyCharIsAlnum

def pyIsWhitespace : String → Bool
  | s => !s.isEmpty && s.toList.all isPyWhitespace

/-- Python `str.isascii()`: every character is in U+0000 to U+007F. Unlike the other `isX`
predicates it is `True` on the empty string. -/
def pyIsAscii (s : String) : Bool :=
  s.toList.all (fun c => c.val ≤ 0x7f)

/-- Python `str.isidentifier`: a letter or underscore, then letters, digits, underscores and the
other characters that can continue an identifier. A keyword counts; the empty string does not. -/
def pyIsIdentifier : String → Bool
  | s =>
      match s.toList with
      | [] => false
      | c :: rest => pyCharIsIdStart c && rest.all pyCharIsIdContinue

/-- Python `str.isprintable`: no control, format, separator, private-use or unassigned character,
apart from the ordinary space. Unlike the other predicates it is `True` on the empty string. -/
def pyIsPrintable : String → Bool
  | s => s.toList.all pyCharIsPrintable


def pyPartition : String → (sep : String) → (String × String × String)
  | s, sep =>
    match sep with
    | "" => PastaLean.pyPanic "ValueError: empty separator"
    | _ =>
      match s.find? sep with
      | some idx =>
          -- let idx := idx.offset.byteIdx
          let chars := s.toList
          let pfx := String.ofList (chars.take idx.offset.byteIdx)
          let suffix := String.ofList (chars.drop (idx.offset.byteIdx + sep.length))
          (pfx, sep, suffix)
      | none => (s, "", "")

theorem pyFind_eq_pyIndex (s sub : String) : pyStringFind s sub ≠ -1 → pyStringFind s sub = pyStringIndex s sub := by
  intro h
  unfold pyStringFind pyStringIndex
  match hm : (pyMatchPositions s sub 0 (s.length : Int)).head? with
  | some i => simp only [Int.ofNat_eq_natCast]
  | none => unfold pyStringFind at h; simp [hm] at h

-- #check String.split

end PastaLean
