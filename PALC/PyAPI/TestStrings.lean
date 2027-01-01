import PastaLean
import PastaLean.PyAPI.Strings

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
