import PastaLean
import PastaLean.PyAPI.Strings
import PastaLean.PyAPI.Unicode
import PastaLean.PyAPI.Bytes

open PastaLean

/-- info: ["alpha", "beta", "gamma"] -/
#guard_msgs in
#eval pySplit "  alpha\tbeta\n gamma  "

/-- info: ["a", "", "b", ""] -/
#guard_msgs in
#eval pySplit "a,,b," ","

/-- info: ["line1", "line2", "line3"] -/
#guard_msgs in
#eval pyStringSplitLines "line1\nline2\nline3"

/-- info: "a-b-c" -/
#guard_msgs in
#eval pyJoin "-" ["a", "b", "c"]

/-- info: "a b c" -/
#guard_msgs in
#eval pyJoin " " "abc"

/-- info: "2026/05/30" -/
#guard_msgs in
#eval pyStringJoin "/" ["2026", "05", "30"]

/-- info: "" -/
#guard_msgs in
#eval pyJoin ":" ([] : List String)

 /-- info: "baaaaa" -/
#guard_msgs in
#eval pyReplace "banana" "n" "a"

/-- info: "bbb" -/
#guard_msgs in
#eval pyReplace "aaa" "a" "b"

/-- info: "trim me" -/
#guard_msgs in
#eval pyStrip "\n\t trim me \r "

 /-- info: "hello" -/
#guard_msgs in
#eval pyStrip "xyxhelloxy" "xy"

/-- info: 2 -/
#guard_msgs in
#eval pyFind "banana" "na"

/-- info: -1 -/
#guard_msgs in
#eval pyFind "banana" "zz"

/-- info: 2 -/
#guard_msgs in
#eval pyStringIndex "banana" "na"

/-- info: true -/
#guard_msgs in
#eval pyStringStartswith "analytics" "ana"

/-- info: false -/
#guard_msgs in
#eval pyStringStartswith "analytics" "lyt"

/-- info: true -/
#guard_msgs in
#eval pyStringEndswith "analytics" "ics"

/-- info: false -/
#guard_msgs in
#eval pyStringEndswith "analytics" "ana"

/-- info: "mixed" -/
#guard_msgs in
#eval pyStringLower "MiXeD"

/-- info: "MIXED" -/
#guard_msgs in
#eval pyStringUpper "MiXeD"

/-- info: "ell" -/
#guard_msgs in
#eval pyStringSlice "hello" (some 1) (some 4)

/-- info: "he" -/
#guard_msgs in
#eval pyStringSlice "hello" (some 0) (some 2)

/-- info: "lo" -/
#guard_msgs in
#eval pyStringSlice "hello" (some 3) none

/-- info: "Hello World'S Foo" -/
#guard_msgs in
#eval pyStringTitle "hello world's foo"

/-- info: "hELLO wORLD" -/
#guard_msgs in
#eval pyStringSwapcase "Hello World"

/-- info: "Hook" -/
#guard_msgs in
#eval pyStringRemovePrefix "TestHook" "Test"

/-- info: "Test" -/
#guard_msgs in
#eval pyStringRemoveSuffix "TestHook" "Hook"

/-- info: "   42" -/
#guard_msgs in
#eval pyStringRjust "42" 5

/-- info: "42   " -/
#guard_msgs in
#eval pyStringLjust "42" 5

/-- info: "*42**" -/
#guard_msgs in
#eval pyStringCenter "42" 5 "*"

-- `str.split()` (no separator) treats Unicode blanks (NBSP U+00A0) as whitespace, like CPython.
#guard pyStringSplit (String.ofList ['a', Char.ofNat 0xa0, 'b', '\t', 'c']) == ["a", "b", "c"]

-- `split()` (no arg) collapses whitespace runs and drops empties, but `split(" ")` splits on the
-- LITERAL space, keeps empties, and does NOT split on other whitespace (`\n`, `\t`) — they differ.
#guard pyStringSplit "a  b\tc" == ["a", "b", "c"]              -- no-arg: whitespace mode
#guard pyStringSplit "a  b" " " == ["a", "", "b"]             -- explicit " ": literal, keeps empties
#guard pyStringSplit "\n\n123 456\n789\n" " " == ["\n\n123", "456\n789\n"]  -- keeps \n inside words

-- `{:02x}` / `{:X}` / `{:o}` / `{:b}` format specs convert an integer to that radix (shared by
-- `str.format` and f-strings via `pyFmtApply`).
#guard pyFmtApply "02x" "153" == "99"
#guard pyFmtApply "X" "255" == "FF"
#guard pyFmtApply "o" "8" == "10"
#guard pyFmtApply "b" "5" == "101"

-- `str.index(sub, start)` searches from `start` (Python's optional 2nd arg).
#guard pyIndex "ababab" "ab" (2 : Int) == 2
#guard pyIndex "abcabc" "bc" (2 : Int) == 4
#guard pyIndex ([1, 2, 3, 2] : List Int) (2 : Int) (2 : Int) == 3

-- `s[-1]` counts from the end, as in Python.
#guard pyStringGetItemStr "pasta" (-1) == "a"

-- A bare `0` in a format spec zero-fills and pads AFTER the sign, which is Python's `=` alignment.
-- The same code serves `d`, the radix types and `f`, so one rule covers all three.
#guard pyFmtApply "05d" "-5" == "-0005"
#guard pyFmtApply "05d" "5" == "00005"
#guard pyFmtApply "06x" "-42" == "-0002a"
#guard pyFmtApply "07.2f" "-1.50" == "-001.50"
#guard pyFmtApply "07.2f" "2.50" == "0002.50"
-- An explicit alignment keeps its own meaning and is not overridden by the `0`.
#guard pyFmtApply ">05d" "-42" == "00-42"
#guard pyFmtApply "<05d" "-42" == "-4200"
#guard pyFmtApply "^06d" "-42" == "0-4200"
#guard pyFmtApply "=5d" "-42" == "-  42"
#guard pyFmtApply "*=6d" "-42" == "-***42"
#guard pyFmtApply "5d" "-42" == "  -42"

-- The whitespace set is CPython's 29 code points, so the Unicode blanks strip and split like ASCII
-- ones, while the zero-width and format characters are left alone.
#guard pyStringStrip (String.singleton (Char.ofNat 0x3000) ++ "ref" ++ String.singleton (Char.ofNat 0x3000)) == "ref"
#guard pyStringStrip (String.singleton (Char.ofNat 0x1680) ++ "ref") == "ref"
#guard pyStringStrip (String.singleton (Char.ofNat 0x2009) ++ "ref") == "ref"
#guard pyStringStrip (String.singleton (Char.ofNat 0x205f) ++ "ref") == "ref"
#guard pyStringStrip (String.singleton (Char.ofNat 0x200b) ++ "ref") == String.singleton (Char.ofNat 0x200b) ++ "ref"
#guard pyStringStrip (String.singleton (Char.ofNat 0xfeff) ++ "ref") == String.singleton (Char.ofNat 0xfeff) ++ "ref"
#guard pyIsWhitespace (String.singleton (Char.ofNat 0x3000)) == true
#guard pyIsWhitespace (String.singleton (Char.ofNat 0x200b)) == false
#guard pyStringSplit ("a" ++ String.singleton (Char.ofNat 0x3000) ++ "b") == ["a", "b"]

-- An explicit `" "` is a character set naming the space, so it leaves a tab alone. Only a missing
-- argument selects the whitespace set.
#guard pyStringStrip "\ta\t" " " == "\ta\t"
#guard pyStringStrip "\ta\t" == "a"
#guard pyStringStrip " \ta\t " " " == "\ta\t"
#guard pyStringLstrip "  a " " " == "a "
#guard pyStringLstrip "\ta" " " == "\ta"
#guard pyStringRstrip " a  " " " == " a"
#guard pyStringRstrip "a\t" " " == "a\t"
#guard pyStrip "xyxhelloxy" "xy" == "hello"

-- `splitlines` breaks at the ten line-boundary code points, counts `\r\n` as one, and keeps the
-- boundary characters under `keepends`. U+001F is whitespace but not a boundary.
#guard pyStringSplitlines "a\nb\n" == ["a", "b"]
#guard pyStringSplitlines "" == []
#guard pyStringSplitlines ("a" ++ String.singleton (Char.ofNat 0x0b) ++ "b") == ["a", "b"]
#guard pyStringSplitlines ("a" ++ String.singleton (Char.ofNat 0x0c) ++ "b") == ["a", "b"]
#guard pyStringSplitlines ("a" ++ String.singleton (Char.ofNat 0x85) ++ "b") == ["a", "b"]
#guard pyStringSplitlines ("a" ++ String.singleton (Char.ofNat 0x2028) ++ "b") == ["a", "b"]
#guard pyStringSplitlines ("a" ++ String.singleton (Char.ofNat 0x1f) ++ "b") == ["a\x1fb"]
#guard pyStringSplitlines ("a" ++ String.singleton (Char.ofNat 0xa0) ++ "b") == ["a\xa0b"]
#guard pyStringSplitlines "a\r\nb" == ["a", "b"]
#guard pyStringSplitlines "a\r\nb\n" true == ["a\r\n", "b\n"]
#guard pyStringSplitlines "a\nb" true == ["a\n", "b"]
#guard pyStringSplitlines "" true == []

-- `expandtabs` pads to the next multiple of `tabsize`, drops the tab when `tabsize ≤ 0`, and
-- restarts the column at a newline or a carriage return.
#guard pyStringExpandtabs "a\tb" 4 == "a   b"
#guard pyStringExpandtabs "a\tb" == "a       b"
#guard pyStringExpandtabs "a\tb" 0 == "ab"
#guard pyStringExpandtabs "ab\tc" 3 == "ab c"
#guard pyStringExpandtabs "abc\td" 3 == "abc   d"
#guard pyStringExpandtabs "abcd\n\te" 4 == "abcd\n    e"
#guard pyStringExpandtabs "" 4 == ""

-- `isascii` is `True` on the empty string, unlike the other `isX` predicates.
#guard pyIsAscii "abc" == true
#guard pyIsAscii "" == true
#guard pyIsAscii (String.singleton (Char.ofNat 0x7f)) == true
#guard pyIsAscii (String.singleton (Char.ofNat 0x80)) == false
#guard pyIsAscii (String.singleton (Char.ofNat 0xe9)) == false

/-! ### Case mapping and classification beyond ASCII

Every value below is CPython's. A character can map to more than one, so `upper` and `swapcase` can
return a longer string than they were given, and a capital sigma lowercases to a final sigma at the
end of a word. -/

/-- The one-character string at code point `n`, so this file stays ASCII. -/
private def ch (n : Nat) : String := String.singleton (Char.ofNat n)

-- A character can map to several: U+00DF to "SS", U+FB00 to "FF", U+0130 to "i" and U+0307.
#guard pyStringUpper (ch 0xdf) == "SS"
#guard pyStringUpper (ch 0xfb00) == "FF"
#guard pyStringUpper (ch 0xe9) == ch 0xc9
#guard pyStringUpper (ch 0x1c5) == ch 0x1c4
#guard pyStringLower (ch 0x130) == "i" ++ ch 0x307
#guard pyStringLower (ch 0x1c5) == ch 0x1c6
#guard pyStringLower (ch 0xdf) == ch 0xdf
#guard pyStringUpper ("a" ++ ch 0xe9 ++ "B") == "A" ++ ch 0xc9 ++ "B"
#guard pyStringLower "STRASSE" == "strasse"

-- The final-sigma rule: a capital sigma lowercases to U+03C2 after a cased character when no cased
-- character follows, and to U+03C3 otherwise.
#guard pyStringLower (ch 0x391 ++ ch 0x3a3) == ch 0x3b1 ++ ch 0x3c2
#guard pyStringLower (ch 0x391 ++ ch 0x3a3 ++ ch 0x391) == ch 0x3b1 ++ ch 0x3c3 ++ ch 0x3b1
#guard pyStringLower (ch 0x3a3) == ch 0x3c3
#guard pyStringTitle ("gree" ++ ch 0x3a3) == "Gree" ++ ch 0x3c2
#guard pyStringSwapcase ("gree" ++ ch 0x3a3) == "GREE" ++ ch 0x3c2
#guard pyStringCapitalize (ch 0x391 ++ ch 0x3a3) == ch 0x391 ++ ch 0x3c2

-- `casefold` maps more than `lower` does: U+00DF folds to "ss" where it lowercases to itself, and a
-- final sigma folds to an ordinary one.
#guard pyStringCasefold (ch 0xdf) == "ss"
#guard pyStringCasefold (ch 0xfb00) == "ff"
#guard pyStringCasefold (ch 0x3c2) == ch 0x3c3
#guard pyStringCasefold (ch 0x3a3) == ch 0x3c3

-- `title` starts a word after any character that is not cased, and `swapcase` leaves a titlecase
-- letter alone.
#guard pyStringTitle "ab c'd" == "Ab C'D"
#guard pyStringTitle (ch 0xdf) == "Ss"
#guard pyStringTitle "STRASSE" == "Strasse"
#guard pyStringSwapcase (ch 0x1c5) == ch 0x1c5
#guard pyStringSwapcase (ch 0xdf) == "SS"
#guard pyStringCapitalize (ch 0x1c5) == ch 0x1c5
#guard pyStringCapitalize "ab c'd" == "Ab c'd"

-- `isdigit`, `isdecimal` and `isnumeric` are three different questions outside ASCII: U+0663 is all
-- three, the superscript two is a digit without being decimal, and one half is numeric only.
#guard pyIsDecimal (ch 0x663) && pyIsDigit (ch 0x663) && pyIsNumeric (ch 0x663)
#guard !pyIsDecimal (ch 0xb2) && pyIsDigit (ch 0xb2) && pyIsNumeric (ch 0xb2)
#guard !pyIsDigit (ch 0xbd) && pyIsNumeric (ch 0xbd)
#guard pyIsAlpha (ch 0xe9) && pyIsAlpha (ch 0x391) && !pyIsAlpha (ch 0x663)
#guard pyIsAlphanum (ch 0xe9) && pyIsAlphanum (ch 0x663) && pyIsAlphanum (ch 0xbd)

-- `islower` and `isupper` ask that no character have the opposite case or be titlecase, and that at
-- least one have their own, so a titlecase letter is neither.
#guard pyIsLower (ch 0xe9) && pyIsUpper (ch 0xc9)
#guard !pyIsLower (ch 0x1c5) && !pyIsUpper (ch 0x1c5)
#guard !pyIsLower ("a" ++ ch 0x1c5)
#guard pyIsLower "abc" && pyIsUpper "ABC"
#guard !pyIsLower "" && !pyIsUpper ""
#guard !pyIsLower "123" && !pyIsUpper "123"
#guard pyIsLower "a1"

-- `isidentifier` and `isprintable`, the two methods the table makes possible.
#guard pyIsIdentifier "x1" && pyIsIdentifier "_" && pyIsIdentifier (ch 0xe9 ++ "x")
#guard !pyIsIdentifier "1x" && !pyIsIdentifier "" && !pyIsIdentifier "a b"
#guard pyIsPrintable "ab c" && pyIsPrintable "" && pyIsPrintable (ch 0xe9)
#guard !pyIsPrintable "a\tb" && !pyIsPrintable (ch 0xad) && !pyIsPrintable (ch 0x2028)

/-!
Structural checks on the generated Unicode tables and their decoder.

The facts pinned here do not change with the Unicode version: every table decodes to the number of
entries the generator counted, every table is sorted and its ranges are disjoint, and every query
with an ASCII branch agrees on all of ASCII with the Lean core function the runtime used before.
The behaviour that does follow the Unicode version is checked against CPython itself, by
`example_scripts/commands/str_methods.py` under `tests/test_libraries.py`.
-/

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

/-!
`str.encode` returns a `PyBytes`, so `len` counts bytes rather than code points, and `bytes.decode`
reads one back. Iteration, indexing, slicing, `in` and hashing are deliberately absent: a program
that needs one fails to elaborate instead of quietly answering about code points.
-/


-- `len` counts bytes. The euro sign is three bytes of UTF-8 and the sharp s is two.
#guard pyLen (pyStringEncode (String.singleton (Char.ofNat 0x20ac))) == (3 : Int)
#guard pyLen (pyStringEncode (String.singleton (Char.ofNat 0xdf))) == (2 : Int)
#guard pyLen (pyStringEncode "abc") == (3 : Int)
#guard pyLen (pyStringEncode "") == (0 : Int)
-- Latin-1 holds the sharp s in one byte where UTF-8 needs two.
#guard pyLen (pyStringEncode (String.singleton (Char.ofNat 0xdf)) "latin-1") == (1 : Int)

-- A codec name is read case-insensitively, with `_` and `-` interchangeable, and the usual aliases.
#guard pyStringEncode "abc" "UTF-8" == pyStringEncode "abc" "utf_8"
#guard pyStringEncode "abc" "utf8" == pyStringEncode "abc" "utf-8"
#guard pyStringEncode "abc" "LATIN1" == pyStringEncode "abc" "latin-1"
#guard pyStringEncode "abc" "latin" == pyStringEncode "abc" "iso-8859-1"
#guard pyStringEncode "abc" "ASCII" == pyStringEncode "abc" "us-ascii"

-- Round trips.
#guard pyBytesDecode (pyStringEncode "abc") == "abc"
#guard pyBytesDecode (pyStringEncode (String.singleton (Char.ofNat 0x20ac))) == String.singleton (Char.ofNat 0x20ac)
#guard pyBytesDecode (pyStringEncode "abc" "ascii") "ascii" == "abc"
#guard pyBytesDecode (pyStringEncode (String.singleton (Char.ofNat 0xe9)) "latin-1") "latin-1"
  == String.singleton (Char.ofNat 0xe9)

-- `repr` of bytes, which is also what `print` shows.
#guard pyBytesRepr (pyStringEncode "abc") == "b'abc'"
#guard pyBytesRepr (pyStringEncode "") == "b''"
#guard pyBytesRepr (pyStringEncode (String.singleton (Char.ofNat 0x20ac))) == "b'\\xe2\\x82\\xac'"
#guard pyBytesRepr (pyStringEncode "a\tb") == "b'a\\tb'"
#guard pyBytesRepr (pyStringEncode "a\nb") == "b'a\\nb'"
#guard pyBytesRepr (pyStringEncode "'") == "b\"'\""
#guard pyBytesRepr (pyStringEncode "\\") == "b'\\\\'"
#guard PyPrintable.pyStringify (pyStringEncode "abc") == "b'abc'"

-- Equality is over the bytes, not the object.
#guard pyStringEncode "abc" == pyStringEncode "abc"
#guard (pyStringEncode "abc" == pyStringEncode "abd") == false
