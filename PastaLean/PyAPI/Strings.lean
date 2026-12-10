import PastaLean.PyAPI.PyPanic
import PastaLean.Imports
import PastaLean.PyAPI.Core
import PastaLean.PyAPI.CommonProtocols.Iterable
import PastaLean.PyAPI.UnicodeProps

namespace PastaLean

/-- Python's whitespace set for `str.split()`/`strip()` — ASCII space/tab/newline/CR plus vertical
tab (`\v`), form feed (`\f`), and the common Unicode blanks NEL (U+0085) and NBSP (U+00A0), so a
`str.split()` on `"a\xa0b"` (a non-breaking space) drops it as CPython does. -/
private def isPyWhitespace (c : Char) : Bool :=
  c = ' ' || c = '\t' || c = '\n' || c = '\r'
    || c.val == 0x0b || c.val == 0x0c || c.val == 0x1c || c.val == 0x1d
    || c.val == 0x1e || c.val == 0x1f || c.val == 0x85 || c.val == 0xa0
    || c.val == 0x2028 || c.val == 0x2029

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

/--
Concrete string implementation for Python `strip`.

When `chars` is omitted, Python strips surrounding whitespace. When `chars` is given,
Python treats it as a set of characters to trim from both ends.
-/
def pyStringStrip : String → (chars : String := " ") → String
  | s, chars =>
      if chars = " " then
        stripBy isPyWhitespace s
      else
        let stripCharSet := chars.toList
        stripBy (fun c => stripCharSet.contains c) s

/-- Python `lstrip`: drop leading whitespace, or leading characters from `chars`. -/
def pyStringLstrip : String → (chars : String := " ") → String
  | s, chars =>
      let p := if chars = " " then isPyWhitespace else (fun c => chars.toList.contains c)
      String.ofList (stripLeftBy p s.toList)

/-- Python `rstrip`: drop trailing whitespace, or trailing characters from `chars`. -/
def pyStringRstrip : String → (chars : String := " ") → String
  | s, chars =>
      let p := if chars = " " then isPyWhitespace else (fun c => chars.toList.contains c)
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

/-- Whether the nearest character of `cs` that is not case-ignorable is cased. The final-sigma rule asks this
of the characters on each side of a capital sigma. -/
private def pyCasedBeyondIgnorable (cs : List Char) : Bool :=
  match cs.dropWhile pyCharIsCaseIgnorable with
  | [] => false
  | d :: _ => pyCharIsCased d

/-- The characters Python's `lower` gives for `c`, one character of a string. `before` is the characters that
precede `c`, nearest first, and `rest` those that follow it. Only a capital sigma depends on its neighbors: it
becomes a final sigma (U+03C2) when a cased character precedes it and none follows, skipping case-ignorable
characters on both sides, and an ordinary sigma otherwise. -/
private def pyLowerCharIn (before rest : List Char) (c : Char) : List Char :=
  if c.val == 0x3A3 && pyCasedBeyondIgnorable before && !(pyCasedBeyondIgnorable rest) then
    [Char.ofNat 0x3C2]
  else pyCharLowerChars c

/-- Lowercase a list of characters in order, given what precedes it (`before`, nearest first). `acc` is the
result so far, reversed, so that the walk is a loop. -/
private def pyLowerFrom (before acc : List Char) : List Char → List Char
  | [] => acc.reverse
  | c :: rest => pyLowerFrom (c :: before) ((pyLowerCharIn before rest c).reverse ++ acc) rest

/-- The characters `f` gives for each character of `s`, in order. -/
private def pyMapChars (f : Char → List Char) (s : String) : String :=
  String.ofList (s.toList.foldl (fun acc c => (f c).reverse ++ acc) []).reverse

/-- Concrete string implementation for Python `lower`. -/
def pyStringLower : String → String
  | s => String.ofList (pyLowerFrom [] [] s.toList)

/-- Concrete string implementation for Python `upper`. -/
def pyStringUpper : String → String
  | s => pyMapChars pyCharUpperChars s

/-- Python `capitalize`: the first character titlecased and the rest lowercased. -/
def pyStringCapitalize : String → String
  | s => match s.toList with
    | [] => ""
    -- Python lowercases the tail, unlike Lean's `String.capitalize` which leaves it unchanged.
    | c :: rest => String.ofList (pyLowerFrom [c] (pyCharTitleChars c).reverse rest)

/-- Walk a string for Python `title`: a character that follows a cased character is lowercased, any other is
titlecased. `prevCased` is whether the previous character is cased, which a letter is and an apostrophe or a
digit is not. `acc` is the result so far, reversed. -/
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

/-- Walk a string for Python `swapcase`: an uppercase character is lowercased and a lowercase one uppercased.
Any other, such as a titlecase letter, stays as it is. `acc` is the result so far, reversed. -/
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

/-- Python `casefold`: a lowercase fit for caseless comparison, which maps more characters than `lower` does. -/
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

/-- Python `str.splitlines()`: split on line boundaries (`\n`, `\r`, `\r\n`), dropping the empty
tail a trailing newline would produce. `"a\nb\n".splitlines() == ["a", "b"]`; `"".splitlines() == []`. -/
def pyStringSplitlines (s : String) : List String :=
  if s.isEmpty then []
  else
    let s := (s.replace "\r\n" "\n").replace "\r" "\n"
    let parts := s.splitOn "\n"
    if s.endsWith "\n" then parts.dropLast else parts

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
def pyStrip : String → (chars : String := " ") → String
  | s, chars => pyStringStrip s chars

def pyStringCount : String → (sub : String) → Int
   | s, "" => s.length + 1
   | s, sub => (s.splitOn sub |>.length) - 1

-- #check String.count
/-- Python `islower`: no character is uppercase or titlecase AND there is at least one lowercase character, so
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

/-- Python `isdecimal`: every character is a decimal digit, such as the Arabic-Indic digits. -/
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

/-- Python `str.isidentifier`: a letter or underscore, then letters, digits, underscores and the other
characters that can continue an identifier. Keywords count, and the empty string does not. -/
def pyIsIdentifier : String → Bool
  | s =>
      match s.toList with
      | [] => false
      | c :: rest => pyCharIsIdStart c && rest.all pyCharIsIdContinue

/-- Python `str.isprintable`: no control, format, separator, private-use or unassigned character, apart from the
ordinary space. Unlike the other predicates it is `True` on the empty string. -/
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
