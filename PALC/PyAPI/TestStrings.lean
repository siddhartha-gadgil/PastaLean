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

-- CPython's whitespace set: Unicode space separators count for strip/split()/isspace;
-- zero-width and format characters do not.
#guard pyStringStrip (String.ofList [Char.ofNat 0x2003, 'r', Char.ofNat 0x3000]) == "r"
#guard pyStringLstrip (String.ofList [Char.ofNat 0x3000, 'r', Char.ofNat 0x3000])
  == String.ofList ['r', Char.ofNat 0x3000]
#guard pyStringRstrip (String.ofList [Char.ofNat 0x3000, 'r', Char.ofNat 0x3000])
  == String.ofList [Char.ofNat 0x3000, 'r']
-- An explicit `" "` is a character set, not the no-argument marker: only U+0020 is removed.
#guard pyStringStrip (String.ofList [Char.ofNat 0x3000]) " " == String.ofList [Char.ofNat 0x3000]
#guard pyStringStrip (String.ofList [Char.ofNat 0x3000]) == ""
#guard pyStringStrip "\ta\t" " " == "\ta\t"
#guard pyStringStrip "  a  " " " == "a"
#guard pyStringLstrip (String.ofList [' ', Char.ofNat 0x3000, 'r']) " "
  == String.ofList [Char.ofNat 0x3000, 'r']
#guard pyStringRstrip (String.ofList ['r', Char.ofNat 0x3000, ' ']) " "
  == String.ofList ['r', Char.ofNat 0x3000]
#guard pyStrip "\ta\t" " " == "\ta\t"
#guard pyStrip "\ta\t" == "a"
#guard pyIsWhitespace (String.ofList [Char.ofNat 0x1680]) == true
#guard pyIsWhitespace (String.ofList [Char.ofNat 0x202f, Char.ofNat 0x205f]) == true
#guard pyIsWhitespace (String.ofList [Char.ofNat 0x200b]) == false
#guard pyStringSplit (String.ofList ['a', Char.ofNat 0x2000, 'b']) == ["a", "b"]

-- splitlines: the ten boundary code points, `\r\n` as one boundary, keepends, U+001F excluded.
#guard pyStringSplitlines "a\r\nb" == ["a", "b"]
#guard pyStringSplitlines "a\n\rb" == ["a", "", "b"]
#guard pyStringSplitlines (String.ofList ['a', Char.ofNat 0x0b, 'b']) == ["a", "b"]
#guard pyStringSplitlines (String.ofList ['a', Char.ofNat 0x85, 'b', Char.ofNat 0x2028, 'c', Char.ofNat 0x2029, 'd'])
  == ["a", "b", "c", "d"]
#guard pyStringSplitlines (String.ofList ['a', Char.ofNat 0x1f, 'b'])
  == [String.ofList ['a', Char.ofNat 0x1f, 'b']]
#guard pyStringSplitlines "a\nb\n" == ["a", "b"]
#guard pyStringSplitlines "" == ([] : List String)
#guard pyStringSplitlines "\n" == [""]
#guard pyStringSplitlines "a\r\nb" (keepends := true) == ["a\r\n", "b"]
#guard pyStringSplitlines "a\nb" true == ["a\n", "b"]
#guard pyStringSplitlines "a\n\rb" true == ["a\n", "\r", "b"]

-- expandtabs: pad to the tab stop, drop tabs at size 0 or below, reset the column at \n and \r.
#guard pyStringExpandtabs "a\tb" == "a" ++ String.ofList (List.replicate 7 ' ') ++ "b"
#guard pyStringExpandtabs "ab\tc" 4 == "ab  c"
#guard pyStringExpandtabs "a\tb" 0 == "ab"
#guard pyStringExpandtabs "a\tb" (-3) == "ab"
#guard pyStringExpandtabs "x\ny\tz" 4 == "x\ny   z"
#guard pyStringExpandtabs "ab\r\tc" 4 == "ab\r" ++ String.ofList (List.replicate 4 ' ') ++ "c"
-- isascii: True on the empty string, U+007F is in, U+0080 and beyond are out.
#guard pyIsAscii "" == true
#guard pyIsAscii "abc" == true
#guard pyIsAscii (String.ofList ['a', Char.ofNat 233]) == false
#guard pyIsAscii (String.ofList [Char.ofNat 0x7f]) == true
#guard pyIsAscii (String.ofList [Char.ofNat 0x80]) == false

-- `{:02x}` / `{:X}` / `{:o}` / `{:b}` format specs convert an integer to that radix (shared by
-- `str.format` and f-strings via `pyFmtApply`).
#guard pyFmtApply "02x" "153" == "99"
#guard pyFmtApply "X" "255" == "FF"
#guard pyFmtApply "o" "8" == "10"
#guard pyFmtApply "b" "5" == "101"

-- A bare `0` flag zero-pads after the sign (Python's `=` alignment); an explicit align wins.
#guard pyFmtApply "05d" "-5" == "-0005"
#guard pyFmtApply "05d" "42" == "00042"
#guard pyFmtApply "02d" "-42" == "-42"
#guard pyFmtApply ">05d" "-42" == "00-42"
#guard pyFmtApply "06x" "-42" == "-0002a"
#guard pyFmtApply "=6d" "-42" == "-" ++ String.ofList (List.replicate 3 ' ') ++ "42"
#guard pyFmtApply "x=6d" "-42" == "-xxx42"

-- `str.index(sub, start)` searches from `start` (Python's optional 2nd arg).
#guard pyIndex "ababab" "ab" (2 : Int) == 2
#guard pyIndex "abcabc" "bc" (2 : Int) == 4
#guard pyIndex ([1, 2, 3, 2] : List Int) (2 : Int) (2 : Int) == 3

-- `s[-1]` counts from the end, as in Python.
#guard pyStringGetItemStr "pasta" (-1) == "a"
