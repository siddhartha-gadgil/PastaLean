import PastaLean.PyAPI.UnicodeTables

namespace PastaLean

/-!
Python's character classes and case mappings for all of Unicode.

The Lean core functions on `Char` (`isAlpha`, `isDigit`, `toLower` and the rest) only know ASCII. What Python
knows beyond ASCII is generated into `PastaLean.UnicodeTables` by `tools/gen_unicode_tables.py`, as packed hex
strings. This module decodes each string once into a sorted array and answers a query by binary search.

Every query tries ASCII first, with the core function the runtime used before these tables existed, so ASCII
behaves as it always did and its hot path never touches a table.
-/

namespace UnicodeProps

/-- The value of one hex digit. Any other character reads as 0: the generated tables hold only `0-9a-f`. -/
private def hexDigitValue (c : Char) : Nat :=
  if c.val ≥ 48 && c.val ≤ 57 then c.toNat - 48
  else if c.val ≥ 97 && c.val ≤ 102 then c.toNat - 87
  else 0

/-- Read `n` hex digits off the front of `cs`: their value, and what is left. -/
private def takeHex : Nat → Nat → List Char → Nat × List Char
  | 0, acc, cs => (acc, cs)
  | _ + 1, acc, [] => (acc, [])
  | n + 1, acc, c :: cs => takeHex n (acc * 16 + hexDigitValue c) cs

/-- Read `n` six-digit code points off the front of `cs` as characters: those, and what is left. -/
private def takeChars : Nat → List Char → List Char × List Char
  | 0, cs => ([], cs)
  | n + 1, cs =>
    let (v, cs) := takeHex 6 0 cs
    let (more, cs) := takeChars n cs
    (Char.ofNat v :: more, cs)

/-- Decode ranges, the first and the last code point as six hex digits each. The first argument is a budget
of entries, which keeps the recursion structural. -/
private def decodeRangesFrom : Nat → List Char → Array (UInt32 × UInt32) → Array (UInt32 × UInt32)
  | 0, _, out => out
  | _ + 1, [], out => out
  | fuel + 1, cs, out =>
    let (first, cs) := takeHex 6 0 cs
    let (last, cs) := takeHex 6 0 cs
    decodeRangesFrom fuel cs (out.push (first.toUInt32, last.toUInt32))

/-- Decode runs, the first and the last code point as six hex digits each and then the decimal value of the
first as two. -/
private def decodeRunsFrom :
    Nat → List Char → Array (UInt32 × UInt32 × UInt32) → Array (UInt32 × UInt32 × UInt32)
  | 0, _, out => out
  | _ + 1, [], out => out
  | fuel + 1, cs, out =>
    let (first, cs) := takeHex 6 0 cs
    let (last, cs) := takeHex 6 0 cs
    let (value, cs) := takeHex 2 0 cs
    decodeRunsFrom fuel cs (out.push (first.toUInt32, last.toUInt32, value.toUInt32))

/-- Decode a map, each entry a six-digit code point, one digit for how many code points it maps to, and those
code points at six digits each. -/
private def decodeMapFrom :
    Nat → List Char → Array (UInt32 × List Char) → Array (UInt32 × List Char)
  | 0, _, out => out
  | _ + 1, [], out => out
  | fuel + 1, cs, out =>
    let (key, cs) := takeHex 6 0 cs
    let (count, cs) := takeHex 1 0 cs
    let (chars, cs) := takeChars count cs
    decodeMapFrom fuel cs (out.push (key.toUInt32, chars))

/-- A table of ranges: twelve hex digits per range. -/
def decodeRanges (s : String) : Array (UInt32 × UInt32) :=
  decodeRangesFrom (s.length / 12 + 1) s.toList #[]

/-- A table of runs: fourteen hex digits per run. -/
def decodeRuns (s : String) : Array (UInt32 × UInt32 × UInt32) :=
  decodeRunsFrom (s.length / 14 + 1) s.toList #[]

/-- A table of mapped code points: at least thirteen hex digits per entry. -/
def decodeMap (s : String) : Array (UInt32 × List Char) :=
  decodeMapFrom (s.length / 13 + 1) s.toList #[]

/-- Binary search of positions `lo` up to `hi` (exclusive) of `t`, which is sorted by `bounds`, for the entry
whose inclusive bounds contain `c`. The first of the three numbers is a step budget: it keeps the recursion
structural, and 32 steps cover any table that fits in memory. -/
def searchFrom {α : Type} [Inhabited α] (t : Array α) (bounds : α → UInt32 × UInt32) (c : UInt32) :
    Nat → Nat → Nat → Option α
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      let entry := t[mid]!
      let (first, last) := bounds entry
      if c < first then searchFrom t bounds c fuel lo mid
      else if last < c then searchFrom t bounds c fuel (mid + 1) hi
      else some entry
    else none

/-- The entry of `t`, sorted by `bounds`, whose bounds contain `c`, if there is one. -/
def searchSorted {α : Type} [Inhabited α] (t : Array α) (bounds : α → UInt32 × UInt32) (c : UInt32) :
    Option α :=
  searchFrom t bounds c 32 0 t.size

/-- Whether `c` lies in one of the sorted, disjoint, inclusive ranges of `t`. -/
def inRanges (t : Array (UInt32 × UInt32)) (c : Char) : Bool :=
  (searchSorted t id c.val).isSome

/-- What the sorted map `t` holds for `c`, if anything. -/
def lookupChars (t : Array (UInt32 × List Char)) (c : Char) : Option (List Char) :=
  match searchSorted t (fun e => (e.1, e.1)) c.val with
  | some (_, chars) => some chars
  | none => none

/-- Characters for which `str.isalpha()` is true. -/
def alphaTable : Array (UInt32 × UInt32) := decodeRanges UnicodeTables.alphaRanges

/-- Characters for which `str.isdecimal()` is true, as runs with the decimal value of the first. -/
def decimalTable : Array (UInt32 × UInt32 × UInt32) := decodeRuns UnicodeTables.decimalRuns

/-- Characters for which `str.isdigit()` is true and `str.isdecimal()` is false. -/
def digitExtraTable : Array (UInt32 × UInt32) := decodeRanges UnicodeTables.digitExtraRanges

/-- Characters for which `str.isnumeric()` is true and `str.isdigit()` is false. -/
def numericExtraTable : Array (UInt32 × UInt32) := decodeRanges UnicodeTables.numericExtraRanges

/-- Characters for which `str.islower()` is true. -/
def lowerTable : Array (UInt32 × UInt32) := decodeRanges UnicodeTables.lowerRanges

/-- Characters for which `str.isupper()` is true. -/
def upperTable : Array (UInt32 × UInt32) := decodeRanges UnicodeTables.upperRanges

/-- Titlecase letters, such as U+01C5. -/
def titleTable : Array (UInt32 × UInt32) := decodeRanges UnicodeTables.titleRanges

/-- Characters with the Cased property. -/
def casedTable : Array (UInt32 × UInt32) := decodeRanges UnicodeTables.casedRanges

/-- Characters with the Case_Ignorable property. -/
def caseIgnorableTable : Array (UInt32 × UInt32) := decodeRanges UnicodeTables.caseIgnorableRanges

/-- Characters for which `str.isprintable()` is true. -/
def printableTable : Array (UInt32 × UInt32) := decodeRanges UnicodeTables.printableRanges

/-- Characters for which `str.isspace()` is true. -/
def spaceTable : Array (UInt32 × UInt32) := decodeRanges UnicodeTables.spaceRanges

/-- Characters that can start an identifier. -/
def idStartTable : Array (UInt32 × UInt32) := decodeRanges UnicodeTables.idStartRanges

/-- Characters that can continue an identifier. -/
def idContinueTable : Array (UInt32 × UInt32) := decodeRanges UnicodeTables.idContinueRanges

/-- What `str.lower()` gives for each character it changes. -/
def lowerMapTable : Array (UInt32 × List Char) := decodeMap UnicodeTables.lowerMap

/-- What `str.upper()` gives for each character it changes. -/
def upperMapTable : Array (UInt32 × List Char) := decodeMap UnicodeTables.upperMap

/-- What `str.title()` gives for each character it changes. -/
def titleMapTable : Array (UInt32 × List Char) := decodeMap UnicodeTables.titleMap

/-- What `str.casefold()` gives for each character it changes. -/
def foldMapTable : Array (UInt32 × List Char) := decodeMap UnicodeTables.foldMap

/-- The decimal value of `c` by the table alone, for a character of any size. -/
def decimalValue? (c : Char) : Option Nat :=
  match searchSorted decimalTable (fun r => (r.1, r.2.1)) c.val with
  | some (first, _, value) => some (value.toNat + (c.val - first).toNat)
  | none => none

end UnicodeProps

/-- Python `ch.isalpha()` for one character. -/
def pyCharIsAlpha (c : Char) : Bool :=
  if c.val < 0x80 then c.isAlpha else UnicodeProps.inRanges UnicodeProps.alphaTable c

/-- The decimal value Python's `int` gives a character: 0 to 9 for a decimal digit of any script, `none`
for every other character. -/
def pyCharDecimalVal? (c : Char) : Option Nat :=
  if c.val < 0x80 then (if c.isDigit then some (c.toNat - 48) else none)
  else UnicodeProps.decimalValue? c

/-- Python `ch.isdecimal()` for one character. -/
def pyCharIsDecimal (c : Char) : Bool :=
  (pyCharDecimalVal? c).isSome

/-- Python `ch.isdigit()` for one character: the decimal digits and the other digits, such as superscripts. -/
def pyCharIsDigit (c : Char) : Bool :=
  if c.val < 0x80 then c.isDigit
  else pyCharIsDecimal c || UnicodeProps.inRanges UnicodeProps.digitExtraTable c

/-- Python `ch.isnumeric()` for one character: the digits and the other numerals, such as fractions. -/
def pyCharIsNumeric (c : Char) : Bool :=
  if c.val < 0x80 then c.isDigit
  else pyCharIsDigit c || UnicodeProps.inRanges UnicodeProps.numericExtraTable c

/-- Python `ch.isalnum()` for one character. -/
def pyCharIsAlnum (c : Char) : Bool :=
  pyCharIsAlpha c || pyCharIsNumeric c

/-- Python `ch.islower()` for one character. -/
def pyCharIsLower (c : Char) : Bool :=
  if c.val < 0x80 then c.isLower else UnicodeProps.inRanges UnicodeProps.lowerTable c

/-- Python `ch.isupper()` for one character. -/
def pyCharIsUpper (c : Char) : Bool :=
  if c.val < 0x80 then c.isUpper else UnicodeProps.inRanges UnicodeProps.upperTable c

/-- Whether `c` is a titlecase letter, a letter that is neither lower nor upper case, such as U+01C5. -/
def pyCharIsTitle (c : Char) : Bool :=
  c.val ≥ 0x80 && UnicodeProps.inRanges UnicodeProps.titleTable c

/-- Whether `c` has the Cased property, which `str.title()` and the final-sigma rule go by. -/
def pyCharIsCased (c : Char) : Bool :=
  if c.val < 0x80 then c.isAlpha else UnicodeProps.inRanges UnicodeProps.casedTable c

/-- Whether `c` has the Case_Ignorable property, which the final-sigma rule skips. -/
def pyCharIsCaseIgnorable (c : Char) : Bool :=
  UnicodeProps.inRanges UnicodeProps.caseIgnorableTable c

/-- Python `ch.isspace()` for one character. -/
def pyCharIsSpace (c : Char) : Bool :=
  UnicodeProps.inRanges UnicodeProps.spaceTable c

/-- Python `ch.isprintable()` for one character. -/
def pyCharIsPrintable (c : Char) : Bool :=
  UnicodeProps.inRanges UnicodeProps.printableTable c

/-- Whether `c` can start a Python identifier: `ch.isidentifier()` for one character. -/
def pyCharIsIdStart (c : Char) : Bool :=
  UnicodeProps.inRanges UnicodeProps.idStartTable c

/-- Whether `c` can continue a Python identifier. -/
def pyCharIsIdContinue (c : Char) : Bool :=
  UnicodeProps.inRanges UnicodeProps.idContinueTable c

/-- The characters `str.lower()` gives for one character, apart from the final-sigma rule, which depends on
the characters around it. A character maps to one to three characters. -/
def pyCharLowerChars (c : Char) : List Char :=
  if c.val < 0x80 then [c.toLower]
  else (UnicodeProps.lookupChars UnicodeProps.lowerMapTable c).getD [c]

/-- The characters `str.upper()` gives for one character. -/
def pyCharUpperChars (c : Char) : List Char :=
  if c.val < 0x80 then [c.toUpper]
  else (UnicodeProps.lookupChars UnicodeProps.upperMapTable c).getD [c]

/-- The characters `str.title()` gives for one character that starts a word. -/
def pyCharTitleChars (c : Char) : List Char :=
  if c.val < 0x80 then [c.toUpper]
  else (UnicodeProps.lookupChars UnicodeProps.titleMapTable c).getD [c]

/-- The characters `str.casefold()` gives for one character. -/
def pyCharFoldChars (c : Char) : List Char :=
  if c.val < 0x80 then [c.toLower]
  else (UnicodeProps.lookupChars UnicodeProps.foldMapTable c).getD [c]

/-- `pyCharLowerChars` as a string. -/
def pyCharLower (c : Char) : String :=
  String.ofList (pyCharLowerChars c)

/-- `pyCharUpperChars` as a string. -/
def pyCharUpper (c : Char) : String :=
  String.ofList (pyCharUpperChars c)

/-- `pyCharTitleChars` as a string. -/
def pyCharTitle (c : Char) : String :=
  String.ofList (pyCharTitleChars c)

/-- `pyCharFoldChars` as a string. -/
def pyCharFold (c : Char) : String :=
  String.ofList (pyCharFoldChars c)

end PastaLean
