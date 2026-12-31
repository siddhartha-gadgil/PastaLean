import PastaLean

namespace Libraries.math

/--
info: 1.414214
-/
#guard_msgs in
#eval pyMathSqrt 2.0

/--
info: 8.000000
-/
#guard_msgs in
#eval pyMathPow 2.0 3.0

/--
info: 1.000000
-/
#guard_msgs in
#eval pyMathCos 0.0

/--
info: 0.000000
-/
#guard_msgs in
#eval pyMathSin 0.0

/--
info: 0.000000
-/
#guard_msgs in
#eval pyMathTan 0.0

/--
info: 1.386294
-/
#guard_msgs in
#eval pyMathLog 4.0

/--
info: 54.598150
-/
#guard_msgs in
#eval pyMathExp 4.0

/--
info: 3.141593
-/
#guard_msgs in
#eval pyMathPi

/--
info: 2.718282
-/
#guard_msgs in
#eval pyMathE

/--
info: 3
-/
#guard_msgs in
#eval pyMathFloor 3.7

/--
info: -4
-/
#guard_msgs in
#eval pyMathFloor (-3.7)

/--
info: 4
-/
#guard_msgs in
#eval pyMathCeil 3.7

/--
info: -3
-/
#guard_msgs in
#eval pyMathCeil (-3.7)

/--
info: 3
-/
#guard_msgs in
#eval pyMathTrunc 3.7

/--
info: -3
-/
#guard_msgs in
#eval pyMathTrunc (-3.7)

/--
info: 6
-/
#guard_msgs in
#eval pyMathGcd 48 18

/--
info: 144
-/
#guard_msgs in
#eval pyMathLcm 48 18

/--
info: 120
-/
#guard_msgs in
#eval pyMathFactorial 5

/-! ### Logarithms past the largest double

`float(2**1024)` already raises `OverflowError`, but CPython takes the logarithm of an int from its
bit length, so these are its own answers. The two-argument form is `log x / log base`, which is why
`log(10**400, 10)` lands just under 400. -/

#guard pyMathLog2 ((2 : Int) ^ 1024) == 1024.0
#guard pyMathLog ((2 : Int) ^ 1024) == 709.782712893384
#guard pyMathLog10 ((10 : Int) ^ 400) == 400.0
#guard pyMathLog ((10 : Int) ^ 400) (10 : Int) == 399.99999999999994
#guard pyMathLog2 ((3 : Int) * 2 ^ 1070) == 1071.584962500721
#guard pyMathLog (8 : Int) (2 : Int) == 3.0
#guard pyMathLog (8 : Int) (2.0 : Float) == 3.0
#guard pyMathLog ((7 : Rat) / 2) == 1.252762968495368

-- A rational out of float range at either end still has `log (n/d) = log n - log d`.
#guard pyMathLog (1 / (10 : Rat) ^ 400) == -921.0340371976182

/-! ### The domain, where CPython raises `ValueError` -/

#guard (pyMathLogOfFloat? Float.log 0.0).isNone
#guard (pyMathLogOfFloat? Float.log (-0.0)).isNone
#guard (pyMathLogOfInt? Float.log 0).isNone
#guard (pyMathLogOfInt? Float.log (-1)).isNone
#guard (pyMathLogOfRat? Float.log 0).isNone
-- A `nan` fails every comparison, so it is in the domain and propagates.
#guard (pyMathLogOfFloat? Float.log (0.0 / 0.0)).isSome

/-! ### `floor`, `ceil` and `trunc` keep an exact argument exact -/

#guard pyMathFloor ((10 : Int) ^ 23) == (10 : Int) ^ 23
#guard pyMathCeil ((10 : Int) ^ 23) == (10 : Int) ^ 23
#guard pyMathFloor ((10 : Int) ^ 400) == (10 : Int) ^ 400
#guard pyMathTrunc ((10 : Int) ^ 400) == (10 : Int) ^ 400
#guard pyMathFloor ((7 : Rat) / 2) == 3
#guard pyMathCeil ((7 : Rat) / 2) == 4
#guard pyMathTrunc (-(7 : Rat) / 2) == -3

end Libraries.math
