import TypeInfer.PyType
import PastaLean.Imports
import Libraries.scipy.ScipyDef
import Libraries.Behaviour

namespace Libraries.scipy

/-- Library-local registry for Python's `scipy` members (flattened across its submodules
`special` / `constants` / `stats` / `linalg`). -/
def scipyMembers : List (String × Lean.Name) :=
  [ -- scipy.constants
  ("pi", ``pyScipyPi),
  ("golden", ``pyScipyGolden),
  ("golden_ratio", ``pyScipyGolden),
  -- scipy.special
  ("factorial", ``pyScipyFactorial),
  ("comb", ``pyScipyComb),
  ("perm", ``pyScipyPerm),
  ("gamma", ``pyScipyGamma),
  ("erf", ``pyScipyErf),
  -- scipy.stats
  ("tmean", ``pyScipyTmean),
  ("gmean", ``pyScipyGmean),
  ("hmean", ``pyScipyHmean),
  -- scipy.linalg
  ("norm", ``pyScipyNorm),
  ("det", ``pyScipyDet),
  -- scipy.integrate
  ("odeint", ``pyScipyOdeint)
  ]

/-- Lookup over `scipyMembers` — the list is the source of truth, so the members stay
enumerable (`Registry.libraryMembers`). -/
def pythonScipyMemberMap? (member : String) : Option Lean.Name := scipyMembers.lookup member

/-- Exact (`ℝ`) versions of scipy scalar members, used in the default numeric mode.
`none` for everything else (those keep their regular `pythonScipyMemberMap?` mapping). -/
def pythonScipyMemberMapReal? (member : String) : Option Lean.Name :=
  match member with
  | "pi" => some ``pyScipyPiR
  | "gamma" => some ``pyScipyGammaR
  | "gmean" => some ``pyScipyGmeanR
  | "norm" => some ``pyScipyNormR
  | _ => none

-- `scipyBehaviour?` (type-inference return shapes) moved to `Libraries/TypeBehaviour.lean`.

end Libraries.scipy
