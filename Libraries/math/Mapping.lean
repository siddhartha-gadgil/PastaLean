import TypeInfer.PyType
import PastaLean.Imports
import Libraries.math.MathDef
import Libraries.Behaviour

namespace Libraries.math
open Libraries

/-- Library-local registry for Python's `math` module members. -/
def mathMembers : List (String × Lean.Name) :=
  [ ("pi", ``pyMathPi),
    ("e", ``pyMathE),
    ("tau", ``pyMathTau),
    ("inf", ``pyMathInf),
    ("nan", ``pyMathNan),
    ("sqrt", ``pyMathSqrt),
    ("sin", ``pyMathSin),
    ("cos", ``pyMathCos),
    ("tan", ``pyMathTan),
    ("asin", ``pyMathAsin),
    ("acos", ``pyMathAcos),
    ("atan", ``pyMathAtan),
    ("sinh", ``pyMathSinh),
    ("cosh", ``pyMathCosh),
    ("tanh", ``pyMathTanh),
    ("expm1", ``pyMathExpm1),
    ("log1p", ``pyMathLog1p),
    ("isnan", ``pyMathIsnan),
    ("isinf", ``pyMathIsinf),
    ("isfinite", ``pyMathIsfinite),
    ("copysign", ``pyMathCopysign),
    ("fmod", ``pyMathFmod),
    ("dist", ``pyMathDist),
    ("prod", ``pyMathProd),
    ("log", ``pyMathLog),
    ("log2", ``pyMathLog2),
    ("log10", ``pyMathLog10),
    ("exp", ``pyMathExp),
    ("fabs", ``pyMathFabs),
    ("floor", ``pyMathFloor),
    ("ceil", ``pyMathCeil),
    ("trunc", ``pyMathTrunc),
    ("pow", ``pyMathPow),
    ("atan2", ``pyMathAtan2),
    ("hypot", ``pyMathHypot),
    ("radians", ``pyMathRadians),
    ("degrees", ``pyMathDegrees),
    ("factorial", ``pyMathFactorial),
    ("gcd", ``pyMathGcd),
    ("lcm", ``pyMathLcm),
    ("isqrt", ``pyMathIsqrt),
    ("comb", ``pyMathComb),
    ("perm", ``pyMathPerm)
  ]

/-- Lookup over `mathMembers` — the list is the source of truth, so the members stay
enumerable (`Registry.libraryMembers`). -/
def pythonMathMemberMap? (member : String) : Option Lean.Name := mathMembers.lookup member

/-- Exact (`ℝ`) versions of the transcendental members, used in the default numeric mode.
`none` for non-transcendental members (those keep their regular `pythonMathMemberMap?` mapping). -/
def pythonMathMemberMapReal? (member : String) : Option Lean.Name :=
  match member with
  | "sqrt" => some ``pyMathSqrtR
  | "exp" => some ``pyMathExpR
  | "log" => some ``pyMathLogR
  | "sin" => some ``pyMathSinR
  | "cos" => some ``pyMathCosR
  | "tan" => some ``pyMathTanR
  | "pi" => some ``pyMathPiR
  | "e" => some ``pyMathER
  | _ => none

/-- Exact-mode overrides that are computable + provable but NOT transcendental (so they go in their
own tier, not the `ℝ` real map): `math.pow` with an integer exponent stays in `ℚ`/`ℤ`. `none`
otherwise (keeps the regular `Float` mapping). -/
def pythonMathMemberMapExact? (member : String) : Option Lean.Name :=
  match member with
  | "pow" => some ``pyMathPowExact
  | _ => none

/-- Members whose function depends on the positional argument count (`math.log(x, base)`); `real` is exact mode. -/
def pythonMathMemberMapArity? (member : String) (nargs : Nat) (real : Bool) : Option Lean.Name :=
  match member, nargs with
  | "log", 2 => some (if real then ``pyMathLogBaseR else ``pyMathLogBase)
  | _, _ => none

-- `mathBehaviour?` (type-inference return shapes) moved to `Libraries/TypeBehaviour.lean` — the
-- Mathlib-free half consumed by the type engine.

end Libraries.math
