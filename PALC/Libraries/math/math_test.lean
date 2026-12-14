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

-- `math.log(x, base)` is `log x / log base` in doubles, printed as CPython prints them.
#guard PastaLean.pyFloatRepr (pyMathLogBase (8.0 : Float) (2 : Int)) == "3.0"
#guard PastaLean.pyFloatRepr (pyMathLogBase (1000.0 : Float) (10 : Int)) == "2.9999999999999996"
#guard PastaLean.pyFloatRepr (pyMathLogBase (0.5 : Float) (10 : Int)) == "-0.30102999566398114"
#guard PastaLean.pyFloatRepr (pyMathLogBase (8 : Int) (2.0 : Float)) == "3.0"
#guard PastaLean.pyFloatRepr (pyMathLogBase (1 : Nat) (3 : Int)) == "0.0"
#guard PastaLean.pyFloatRepr (pyMathLogBase (2.0 : Float) (1.0 / 0.0 : Float)) == "0.0"

-- The domain: `x ≤ 0` raises `ValueError` (so do `-0.0` and `-inf`), `nan` passes through.
#guard pyMathLog? (0.0 : Float) == none
#guard pyMathLog? (-0.0 : Float) == none
#guard pyMathLog? (-1.0 / 0.0 : Float) == none
#guard pyMathLog? (0 : Int) == none
#guard pyMathLog? (1.0 : Float) == some 0.0
#guard (pyMathLog? (0.0 / 0.0 : Float)).isSome

-- An int past the largest double still has a logarithm, from its leading bits and bit length.
#guard PastaLean.pyFloatRepr (pyMathLog ((2 : Int) ^ 1024)) == "709.782712893384"
#guard PastaLean.pyFloatRepr (pyMathLogBase ((2 : Int) ^ 1024) (2 : Int)) == "1024.0"
#guard PastaLean.pyFloatRepr (pyMathLog2 ((2 : Int) ^ 1024)) == "1024.0"
#guard PastaLean.pyFloatRepr (pyMathLogBase ((2 : Int) ^ 100) (2 : Int)) == "100.0"
#guard PastaLean.pyFloatRepr (pyMathLog ((10 : Int) ^ 400)) == "921.0340371976182"
#guard PastaLean.pyFloatRepr (pyMathLogBase ((10 : Int) ^ 400) (10 : Int)) == "399.99999999999994"
#guard pyMathLog? (-((2 : Int) ^ 1024)) == none
#guard pyMathLog? false == none
#guard pyMathLog true == 0.0

-- Only the two-argument `log` is arity-dependent; every other call keeps its regular mapping.
#guard pythonMathMemberMapArity? "log" 2 false == some ``pyMathLogBase
#guard pythonMathMemberMapArity? "log" 2 true == some ``pyMathLogBaseR
#guard pythonMathMemberMapArity? "log" 1 false == none
#guard pythonMathMemberMapArity? "sqrt" 2 false == none

noncomputable example : Real := pyMathLogBaseR (0.5 : Rat) (2 : Int)

end Libraries.math
