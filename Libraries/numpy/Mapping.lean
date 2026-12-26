import TypeInfer.PyType
import PastaLean.Imports
import Libraries.numpy.Statistics
import Libraries.numpy.LinearAlgebra
import Libraries.numpy.Creation
import Libraries.Behaviour
import Libraries.TypeBehaviour
import Libraries.numpy.NumpyDef

namespace Libraries.numpy

/-- Exact-mode overrides: the constructors, whose field cannot be inferred from an argument, are
`ℚ`-valued so numpy results compose with the surrounding provable code. -/
def pythonNumpyMemberMapExact? (member : String) : Option Lean.Name :=
  match member with
  | "zeros" => some ``pyNumpyZerosRat
  | "ones" => some ``pyNumpyOnesRat
  | "eye" | "identity" => some ``pyNumpyEyeRat
  | _ => none

/-- Library-local registry for NumPy-style helpers. -/
def numpyMembers : List (String × Lean.Name) :=
  [ ("array", ``pyNumpyArray),
    ("asarray", ``pyNumpyArray),
    -- `np.copy(x)` is a shallow copy; our containers are immutable values, so it is the identity.
    ("copy", ``pyNumpyCopy),
    ("shape", ``pyNumpyShape),
    ("empty", ``pyNumpyEmpty),
    ("full", ``pyNumpyFull),
    ("arange", ``pyNumpyArange),
    ("linspace", ``pyNumpyLinspace),
    ("logspace", ``pyNumpyLogspace),
    ("meshgrid", ``pyNumpyMeshgrid),
    ("zeros", ``pyNumpyZerosFloat),
    ("ones", ``pyNumpyOnesFloat),
    ("eye", ``pyNumpyEyeFloat),
    ("identity", ``pyNumpyEyeFloat),
    ("reshape", ``pyNumpyReshape),
    ("transpose", ``pyNumpyTranspose),
    ("expand_dims", ``pyNumpyExpandDims),
    ("squeeze", ``pyNumpySqueeze),
    ("concatenate", ``pyNumpyConcatenate),
    ("vstack", ``pyNumpyVstack),
    ("hstack", ``pyNumpyHstack),
    ("split", ``pyNumpySplit),
    ("tile", ``pyNumpyTile),
    ("add", ``pyNumpyAdd),
    ("subtract", ``pyNumpySubtract),
    ("multiply", ``pyNumpyMultiply),
    ("scale", ``pyNumpyScale),
    ("dot", ``pyNumpyDot),
    ("matmul", ``pyNumpyMatmul),
    ("min", ``pyNumpyMin),
    ("max", ``pyNumpyMax),
    ("argmin", ``pyNumpyArgmin),
    ("argmax", ``pyNumpyArgmax),
    ("median", ``pyNumpyMedian),
    ("sum", ``pyNumpySum),
    ("mean", ``pyNumpyMean),
    ("average", ``pyNumpyAverage),
    ("var", ``pyNumpyVar),
    ("std", ``pyNumpyStd),
    ("cov", ``pyNumpyCov),
    ("corrcoef", ``pyNumpyCorrcoef),
    ("percentile", ``pyNumpyPercentile),
    ("ptp", ``pyNumpyPtp),
    ("prod", ``pyNumpyProd),
    ("cumsum", ``pyNumpyCumsum),
    ("cumprod", ``pyNumpyCumprod),
    ("diff", ``pyNumpyDiff),
    ("sign", ``pyNumpySign),
    ("abs", ``pyNumpyAbs),
    ("absolute", ``pyNumpyAbs),
    ("maximum", ``pyNumpyMaximum),
    ("minimum", ``pyNumpyMinimum),
    ("power", ``pyNumpyPower),
    ("clip", ``pyNumpyClip),
    ("round", ``pyNumpyRound),
    ("exp", ``pyNumpyExp),
    ("log", ``pyNumpyLog),
    ("log10", ``pyNumpyLog10),
    ("log2", ``pyNumpyLog2),
    ("sqrt", ``pyNumpySqrt),
    ("norm", ``pyNumpyNorm),
    ("trace", ``pyNumpyTrace),
    ("flatten", ``pyNumpyFlatten),
    ("ravel", ``pyNumpyFlatten),
    ("any", ``pyNumpyAny),
    ("all", ``pyNumpyAll),
    ("isin", ``pyNumpyIsin),
    ("logical_and", ``pyNumpyLogicalAnd),
    ("logical_or", ``pyNumpyLogicalOr),
    ("logical_not", ``pyNumpyLogicalNot),
    ("isclose", ``pyNumpyIsclose),
    ("sort", ``pyNumpySort),
    ("argsort", ``pyNumpyArgsort),
    ("searchsorted", ``pyNumpySearchsorted),
    ("unique", ``pyNumpyUnique),
    ("where", ``pyNumpyWhere),
    ("nonzero", ``pyNumpyNonzero),
    ("argwhere", ``pyNumpyArgwhere),
    ("extract", ``pyNumpyExtract),
    ("take", ``pyNumpyTake),
    ("put", ``pyNumpyPut),
    ("det", ``pyNumpyDet),
    ("inv", ``pyNumpyInv),
    ("solve", ``pyNumpySolve)
  ]

/-- Lookup over `numpyMembers` — the list is the source of truth, so the members stay
enumerable (`Registry.libraryMembers`). -/
def pythonNumpyMemberMap? (member : String) : Option Lean.Name := numpyMembers.lookup member

/-- Exact (`ℝ`) versions of the transcendental members, used in the default numeric mode.
`none` for everything else (those keep their regular `pythonNumpyMemberMap?` mapping). -/
def pythonNumpyMemberMapReal? (member : String) : Option Lean.Name :=
  match member with
  | "exp" => some ``pyNumpyExpR
  | "log" => some ``pyNumpyLogR
  | "log10" => some ``pyNumpyLog10R
  | "log2" => some ``pyNumpyLog2R
  | "sqrt" => some ``pyNumpySqrtR
  | "std" => some ``pyNumpyStdR
  | _ => none

-- `scalarField` + the return shapes (`numpyTypeBehaviours`) moved to
-- `Libraries/TypeBehaviour.lean` — the Mathlib-free half consumed by the type engine.

/-- The codegen view of `numpy`: the type-only shapes plus the members that mutate an argument in
place. `np.put(a, idx, vals)` writes into `a`, so without a `mutator` the call would be lowered to a
discarded `let _ := …` and the write lost. -/
def numpyBehaviours : List (String × Libraries.Behaviour) :=
  numpyTypeBehaviours ++
    [("put", { mutator := some { stmtFn := ``pyNumpyPut } })]

end Libraries.numpy
