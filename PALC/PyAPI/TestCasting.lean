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

-- Decimal digits of any script parse, each read as its own value; other numerals still do not.
#guard pyParseIntLiteral? (String.singleton (Char.ofNat 0x663)) == some 3
#guard pyParseIntLiteral? ("1" ++ String.singleton (Char.ofNat 0x663)) == some 13
#guard pyParseIntLiteral? (String.ofList [Char.ofNat 0xFF11, Char.ofNat 0xFF12]) == some 12
#guard pyParseIntLiteral? (String.singleton (Char.ofNat 0x1D7CF)) == some 1
#guard pyParseIntLiteral? (String.singleton (Char.ofNat 0x660)) == some 0
#guard pyParseIntLiteral? (String.ofList [Char.ofNat 0x663, '_', Char.ofNat 0x663]) == some 33
#guard pyParseIntLiteral? ("-" ++ String.singleton (Char.ofNat 0x663)) == some (-3)
#guard pyParseIntLiteral? (String.singleton (Char.ofNat 0xB2)) == none
#guard pyParseIntLiteral? (String.singleton (Char.ofNat 0xBD)) == none

-- Whitespace beyond ASCII around the text is ignored, but not inside it.
#guard pyParseIntLiteral? (String.ofList [Char.ofNat 0xA0, '5', Char.ofNat 0x3000]) == some 5
#guard pyParseIntLiteral? (String.ofList [' ', Char.ofNat 0xA0, '5', ' ']) == some 5
#guard pyParseIntLiteral? (String.ofList ['5', Char.ofNat 0xA0, '5']) == none

-- Around the text, ASCII ignores a space and U+0009 to U+000D (vertical tab, form feed), but not U+001C to U+001F.
#guard pyParseIntLiteral? (String.ofList [Char.ofNat 0x0B, '5']) == some 5
#guard pyParseIntLiteral? (String.ofList ['5', Char.ofNat 0x0C]) == some 5
#guard pyParseIntLiteral? (String.ofList [Char.ofNat 0x1C, '5']) == none
#guard pyParseIntLiteral? (String.ofList ['5', Char.ofNat 0x1F]) == none

-- `int(s, base)` reads the same digits.
#guard pyIntBase (String.singleton (Char.ofNat 0x663)) 8 == 3
#guard pyIntBase ("f" ++ String.singleton (Char.ofNat 0x663)) 16 == 243
#guard pyIntBase "ff" 16 == 255
#guard pyIntBase "  -0b101 " 2 == (-5)
#guard pyIntBase (String.ofList [Char.ofNat 0x0B, 'f', 'f', Char.ofNat 0x0C]) 16 == 255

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
