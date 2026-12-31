import PastaLean
import PastaLean.PyAPI.UnicodeProps

open PastaLean

/-!
Structural checks on the generated Unicode tables and their decoder.

The facts pinned here do not change with the Unicode version: every table decodes to the number of
entries the generator counted, every table is sorted and its ranges are disjoint, and every query
with an ASCII branch agrees on all of ASCII with the Lean core function the runtime used before.
The behaviour that does follow the Unicode version is checked against CPython itself, by
`example_scripts/commands/str_unicode.py` under `tests/test_libraries.py`.
-/

namespace PALC.TestUnicode

/-! ### The decoder, on tables written by hand -/

-- Two ranges: U+0041 to U+005A and U+0061 to U+007A.
#guard UnicodeProps.decodeRanges "00004100005a00006100007a" ==
  #[((0x41 : UInt32), (0x5a : UInt32)), ((0x61 : UInt32), (0x7a : UInt32))]
#guard UnicodeProps.decodeRanges "" == #[]
-- One run: U+0030 to U+0039, the first character having decimal value 0.
#guard UnicodeProps.decodeRuns "00003000003900" == #[((0x30 : UInt32), (0x39 : UInt32), (0 : UInt32))]
-- Two map entries: U+00DF maps to two characters, U+0041 to one.
#guard UnicodeProps.decodeMap "0000df2000053000053000041100061" ==
  #[((0xdf : UInt32), ['S', 'S']), ((0x41 : UInt32), ['a'])]

#guard UnicodeProps.inRanges (UnicodeProps.decodeRanges "00004100005a") 'A' == true
#guard UnicodeProps.inRanges (UnicodeProps.decodeRanges "00004100005a") 'Z' == true
#guard UnicodeProps.inRanges (UnicodeProps.decodeRanges "00004100005a") 'a' == false
#guard UnicodeProps.lookupChars (UnicodeProps.decodeMap "0000df2000053000053") (Char.ofNat 0xdf) == some ['S', 'S']
#guard UnicodeProps.lookupChars (UnicodeProps.decodeMap "0000df2000053000053") 'a' == none

/-! ### Every table decodes completely, and is sorted with disjoint ranges -/

/-- Whether an array of ranges ascends and never overlaps, which the binary search relies on. -/
private def sortedDisjoint (t : Array (UInt32 × UInt32)) : Bool :=
  (List.range t.size).all fun i =>
    let (first, last) := t[i]!
    first ≤ last && (i == 0 || (t[i - 1]!).2 < first)

/-- Whether a decoded map ascends by key, which the binary search relies on. -/
private def sortedKeys (t : Array (UInt32 × List Char)) : Bool :=
  (List.range t.size).all fun i => i == 0 || (t[i - 1]!).1 < (t[i]!).1

#guard UnicodeProps.alphaTable.size == UnicodeTables.alphaRangesCount
#guard UnicodeProps.decimalTable.size == UnicodeTables.decimalRunsCount
#guard UnicodeProps.digitExtraTable.size == UnicodeTables.digitExtraRangesCount
#guard UnicodeProps.numericExtraTable.size == UnicodeTables.numericExtraRangesCount
#guard UnicodeProps.lowerTable.size == UnicodeTables.lowerRangesCount
#guard UnicodeProps.upperTable.size == UnicodeTables.upperRangesCount
#guard UnicodeProps.titleTable.size == UnicodeTables.titleRangesCount
#guard UnicodeProps.casedTable.size == UnicodeTables.casedRangesCount
#guard UnicodeProps.caseIgnorableTable.size == UnicodeTables.caseIgnorableRangesCount
#guard UnicodeProps.printableTable.size == UnicodeTables.printableRangesCount
#guard UnicodeProps.spaceTable.size == UnicodeTables.spaceRangesCount
#guard UnicodeProps.idStartTable.size == UnicodeTables.idStartRangesCount
#guard UnicodeProps.idContinueTable.size == UnicodeTables.idContinueRangesCount
#guard UnicodeProps.lowerMapTable.size == UnicodeTables.lowerMapCount
#guard UnicodeProps.upperMapTable.size == UnicodeTables.upperMapCount
#guard UnicodeProps.titleMapTable.size == UnicodeTables.titleMapCount
#guard UnicodeProps.foldMapTable.size == UnicodeTables.foldMapCount

#guard sortedDisjoint UnicodeProps.alphaTable
#guard sortedDisjoint UnicodeProps.digitExtraTable
#guard sortedDisjoint UnicodeProps.numericExtraTable
#guard sortedDisjoint UnicodeProps.lowerTable
#guard sortedDisjoint UnicodeProps.upperTable
#guard sortedDisjoint UnicodeProps.titleTable
#guard sortedDisjoint UnicodeProps.casedTable
#guard sortedDisjoint UnicodeProps.caseIgnorableTable
#guard sortedDisjoint UnicodeProps.printableTable
#guard sortedDisjoint UnicodeProps.spaceTable
#guard sortedDisjoint UnicodeProps.idStartTable
#guard sortedDisjoint UnicodeProps.idContinueTable
#guard sortedKeys UnicodeProps.lowerMapTable
#guard sortedKeys UnicodeProps.upperMapTable
#guard sortedKeys UnicodeProps.titleMapTable
#guard sortedKeys UnicodeProps.foldMapTable

/-! ### ASCII still answers exactly as it did before the tables arrived -/

/-- Whether `p` holds for every ASCII character. -/
private def allAscii (p : Char → Bool) : Bool :=
  (List.range 0x80).all fun n => p (Char.ofNat n)

#guard allAscii fun c => pyCharIsAlpha c == c.isAlpha
#guard allAscii fun c => pyCharIsDecimal c == c.isDigit
#guard allAscii fun c => pyCharIsDigit c == c.isDigit
#guard allAscii fun c => pyCharIsNumeric c == c.isDigit
#guard allAscii fun c => pyCharIsAlnum c == c.isAlphanum
#guard allAscii fun c => pyCharIsLower c == c.isLower
#guard allAscii fun c => pyCharIsUpper c == c.isUpper
#guard allAscii fun c => pyCharIsTitle c == false
#guard allAscii fun c => pyCharIsCased c == c.isAlpha
#guard allAscii fun c => pyCharLowerChars c == [c.toLower]
#guard allAscii fun c => pyCharUpperChars c == [c.toUpper]
#guard allAscii fun c => pyCharTitleChars c == [c.toUpper]
#guard allAscii fun c => pyCharFoldChars c == [c.toLower]
#guard allAscii fun c => (pyCharDecimalVal? c).isSome == c.isDigit
#guard (List.range 10).all fun n => pyCharDecimalVal? (Char.ofNat (48 + n)) == some n

-- The queries with no ASCII branch read their table for every character, so ASCII is pinned here.
#guard allAscii fun c => pyCharIsPrintable c == (c.val ≥ 0x20 && c.val < 0x7f)
#guard allAscii fun c => pyCharIsSpace c == (c == ' ' || (c.val ≥ 9 && c.val ≤ 13) || (c.val ≥ 0x1c && c.val ≤ 0x1f))
#guard allAscii fun c => pyCharIsIdStart c == (c.isAlpha || c == '_')
#guard allAscii fun c => pyCharIsIdContinue c == (c.isAlphanum || c == '_')

end PALC.TestUnicode
