import PastaLean.PyAPI.Builtins.Casting

open PastaLean

/-- info: 42 -/
#guard_msgs in
#eval pyInt "42"

/-- info: -7 -/
#guard_msgs in
#eval pyInt "  -7  "

/-- info: 1 -/
#guard_msgs in
#eval pyInt true

-- `int(s)` accepts Python's literal syntax; anything else is a ValueError (`pyPanic`).
#guard pyParseIntLiteral? "  -1_000 " == some (-1000)
#guard pyParseIntLiteral? "+7" == some 7
#guard pyParseIntLiteral? "oops" == none
#guard pyParseIntLiteral? "1__0" == none
#guard pyParseIntLiteral? "_1" == none
#guard pyParseIntLiteral? "" == none

-- `float(str)` must actually parse decimals (a stub once returned 0.0 for everything but
-- inf/nan, silently breaking `float(input())`). Only exact-in-binary values are guarded.
#guard pyFloat "2.75" == (2.75 : Float)
#guard pyFloat "  -0.5 " == (-0.5 : Float)
#guard pyFloat "10" == (10.0 : Float)
#guard pyFloat "oops" == (0.0 : Float)

/-- info: "[1, 2, 3]" -/
#guard_msgs in
#eval pyStr ([1, 2, 3] : List Int)

/-- info: "True" -/
#guard_msgs in
#eval pyStr true

/-- info: "None" -/
#guard_msgs in
#eval pyStr (none : Option Int)

/-- info: ["a", "b", "c"] -/
#guard_msgs in
#eval pyList "abc"

/-- info: [1, 2, 3] -/
#guard_msgs in
#eval pyList ([1, 2, 3] : List Int)

/-- info: [1, 2] -/
#guard_msgs in
#eval pyList ((1, 2) : Int × Int)

-- `int()` reads a decimal digit of any script, each as its own value, and skips the whitespace
-- CPython's `int()` skips: U+000B and U+000C in ASCII, and beyond it every character `str.isspace`
-- accepts. U+001C to U+001F are whitespace for `isspace` but not for `int()`.
#guard pyInt (String.singleton (Char.ofNat 0x663)) == (3 : Int)
#guard pyInt (String.singleton (Char.ofNat 0x663) ++ String.singleton (Char.ofNat 0x664)) == (34 : Int)
#guard pyInt (String.singleton (Char.ofNat 0x6f5)) == (5 : Int)
#guard pyInt "  42  " == (42 : Int)
#guard pyInt "\x0b42\x0c" == (42 : Int)
#guard pyInt (String.singleton (Char.ofNat 0xa0) ++ "42" ++ String.singleton (Char.ofNat 0x3000)) == (42 : Int)
#guard pyInt "-1_000" == (-1000 : Int)
#guard pyParseIntLiteral? (String.singleton (Char.ofNat 0x1c) ++ "42") == none
#guard pyParseIntLiteral? (String.singleton (Char.ofNat 0xb2)) == none
#guard pyIntBase (String.singleton (Char.ofNat 0x663)) 10 == (3 : Int)
#guard pyIntBase "ff" 16 == (255 : Int)
#guard pyIntBase "z" 36 == (35 : Int)
