import TypeInfer.PyType
import Libraries.Behaviour

/-!
# Type-inference behaviour — the Mathlib-free half of the library `Behaviour` records

`TypeInfer` needs only two of a `Behaviour` record's fields — `returns` and `teaches?` (the ones
tagged `[inference]`). The `[codegen]` fields (`mutator`/`keyedVariant`/…) carry *checked* runtime
names (`` ``Converted.heapify ``), which drag each library's runtime shim — and, transitively, Mathlib — into
the import closure. Elaborating those names is a code-generation concern the type engine never reads.

So the pure return-shape behaviour of every library member lives here, importing only `PyType` and the
combinators — no runtime, no Mathlib. `Libraries/*/Mapping.lean` keeps the full records (behaviour +
codegen names) for the code generator; `Registry` aggregates those. This module aggregates the
type-only view (`memberTypeBehaviour?`/`bareTypeBehaviour?`/`libraryMemberReturn?`) that
`TypeInfer/Rules.lean` consumes, so the inference engine builds free of the runtime.

Members whose only behaviour is a mutation or a keyed-variant (`heapq.heapify`, all of `bisect`) carry
no `returns`/`teaches?`, so they are simply absent here — the type engine learns nothing from them.
-/

namespace Libraries.math
open Libraries

/-- Return type of a `math` member, for TypeInfer. Mode-agnostic (`.float` becomes `ℚ`/`ℝ`/`Float`
in codegen per numeric mode; transcendentals go to `ℝ` via the real-flow pass). -/
def mathBehaviours : List (String × Behaviour) :=
  open Behaviour in
  (["sqrt", "sin", "cos", "tan", "asin", "acos", "atan", "sinh", "cosh", "tanh", "exp", "log",
    "log2", "log10", "fabs", "pow", "atan2", "hypot", "expm1", "log1p", "copysign", "fmod",
    "dist", "radians", "degrees"].map (·, const .float)) ++
  (["floor", "ceil", "trunc", "factorial", "gcd", "lcm", "isqrt", "comb", "perm",
    "prod"].map (·, const .int)) ++
  (["isnan", "isinf", "isfinite"].map (·, const .bool))

/-- Lookup over `mathBehaviours`, the enumerable source of truth. -/
def mathBehaviour? (member : String) : Option Behaviour := mathBehaviours.lookup member

end Libraries.math

namespace Libraries.numpy
open Libraries

/-- Peel a nested list to its scalar element (`List (List ℚ)` → `ℚ`). -/
partial def scalarField : TypeInfer.PyType → TypeInfer.PyType
  | .list e => scalarField e
  | t => t

/-- A behaviour whose result is a function of the FIRST argument's type alone. -/
def ofArg0 (f : TypeInfer.PyType → TypeInfer.PyType) : Libraries.Behaviour :=
  { returns := fun as => f ((as[0]?).getD .unknown) }

/-- numpy member behaviour — the return type as a function of the FIRST argument's type, since the
shims are polymorphic over the field (`np.dot` of `ℚ` vectors gives `ℚ`). Absent = let Lean infer it.
Reductions/elementwise/creators always return `Float` (never the caller's `ℚ`), so they are omitted
and left for Lean to infer — forcing `ℚ` in exact mode would clash with the shim. -/
def numpyBehaviours : List (String × Libraries.Behaviour) :=
  -- `dot` is the one field-scalar reduction (`… → γ`): result = the arg's scalar field.
  [("dot", ofArg0 scalarField)] ++
  -- Field-preserving matrix ops (`… → List (List α)`): result has the arg's shape and field.
  (["add", "subtract", "multiply", "scale", "matmul"].map (·, ofArg0 id)) ++
  (["argmax", "argmin", "searchsorted"].map (·, ofArg0 fun _ => .int)) ++
  (["argsort", "nonzero", "shape"].map (·, ofArg0 fun _ => .list .int)) ++
  (["any", "all"].map (·, ofArg0 fun _ => .bool))

/-- Lookup over `numpyBehaviours`, the enumerable source of truth. -/
def numpyBehaviour? (member : String) : Option Libraries.Behaviour := numpyBehaviours.lookup member

end Libraries.numpy

namespace Libraries.scipy

/-- Return type of a `scipy` member, for TypeInfer (all `.float` in this supported subset). -/
def scipyBehaviours : List (String × Libraries.Behaviour) :=
  ["factorial", "comb", "perm", "gamma", "erf", "pi", "golden", "golden_ratio", "tmean",
   "gmean", "hmean", "norm", "det"].map (·, Libraries.Behaviour.const .float)

/-- Lookup over `scipyBehaviours`, the enumerable source of truth. -/
def scipyBehaviour? (member : String) : Option Libraries.Behaviour := scipyBehaviours.lookup member

end Libraries.scipy

namespace Libraries.itertools
open Libraries TypeInfer

/-- The combinatorial members back each result combination with a Lean `List`, not a tuple
(`pyProduct : List α → List (List β)`, and likewise `pyCombinations`/`pyPermutations`), so the
element is `list[E]` and a for-target over it must INDEX. Declaring `listOfTuples` here instead made
codegen `Prod`-project the target and the program failed to compile. -/
private def listOfCombinations (elem : List PyType → PyType) : Behaviour :=
  { returns := fun as => .list (.list (elem as)) }

/-- itertools members' return shapes (`chain` → list of the args' common element type; `product` →
list of combinations of every argument's element; `combinations`/`permutations` → combinations of
the single iterable's element; `accumulate` → running fold; `pairwise` → consecutive
`(elem, elem)` pairs), and the unbounded-iterator shape for the desugarer (`count`/`cycle`/`repeat`). -/
def itertoolsBehaviours : List (String × Behaviour) :=
  open Behaviour in
  [ ("chain",      listOfJoined),
    ("product",    listOfCombinations (fun as => PyType.joinAll (as.map (·.elemType)))),
    ("combinations", listOfCombinations (fun as => ((as[0]?).getD PyType.unknown).elemType)),
    ("combinations_with_replacement",
                   listOfCombinations (fun as => ((as[0]?).getD PyType.unknown).elemType)),
    ("permutations", listOfCombinations (fun as => ((as[0]?).getD PyType.unknown).elemType)),
    ("accumulate", listOf 0),
    ("pairwise",   adjacentPairs),
    ("count",      { infiniteIter := some .counter }),
    ("cycle",      { infiniteIter := some .cyclic }),
    ("repeat",     { infiniteIter := some .constant })
  ]

/-- Lookup over `itertoolsBehaviours`, the enumerable source of truth. -/
def itertoolsBehaviour? (member : String) : Option Behaviour := itertoolsBehaviours.lookup member

end Libraries.itertools

namespace Libraries.collections
open Libraries TypeInfer

/-- Return-type behaviour of `collections` constructors: `Counter(xs)` is a `dict[elem, int]`;
`deque(xs)` a list of `xs`'s element; `OrderedDict(d)` passes its dict through. (`defaultdict` reads
its factory ARGUMENT's name, not a type, so it stays in the engine's `builtinReturn`.) -/
def collectionsBehaviours : List (String × Behaviour) :=
  open Behaviour in
  [ ("Counter",     counterOf 0),
    ("OrderedDict", argType 0),
    ("deque",       listOf 0)
  ]

/-- Lookup over `collectionsBehaviours`, the enumerable source of truth. -/
def collectionsBehaviour? (member : String) : Option Behaviour :=
  collectionsBehaviours.lookup member

end Libraries.collections

namespace Libraries.functools
open Libraries

/-- Behaviour of the `functools` members the core codegen must know something extra about.
`cmp_to_key` turns a 3-way comparator into a sort key, which has no runtime object here — the sort
paths unwrap it and use the comparator directly. -/
def functoolsBehaviours : List (String × Behaviour) :=
  [ ("cmp_to_key", { cmpKeyWrapper := true }) ]

/-- Lookup over `functoolsBehaviours`, the enumerable source of truth. -/
def functoolsBehaviour? (member : String) : Option Behaviour := functoolsBehaviours.lookup member

end Libraries.functools

namespace Libraries.hashlib
open Libraries

/-- `md5(...)` carries the message through and `hexdigest()` digests it, so both are `str`. The
constructors also declare `constructsObject`, so `m = hashlib.md5()` makes `m.update(...)` dispatch
here instead of to the dict/set `update`. -/
def hashlibBehaviours : List (String × Behaviour) :=
  open Behaviour in
  (["md5", "sha256"].map (·, { const .str with constructsObject := true })) ++
  (["hexdigest", "digest", "update"].map (·, const .str))

/-- Lookup over `hashlibBehaviours`, the enumerable source of truth. -/
def hashlibBehaviour? (member : String) : Option Behaviour := hashlibBehaviours.lookup member

end Libraries.hashlib

namespace Libraries.json
open Libraries

/-- `loads` yields a dynamic value (`PyAny`); `dumps` a `str`. -/
def jsonBehaviours : List (String × Behaviour) :=
  open Behaviour in
  [ ("loads", const .any), ("dumps", const .str) ]

/-- Lookup over `jsonBehaviours`, the enumerable source of truth. -/
def jsonBehaviour? (member : String) : Option Behaviour := jsonBehaviours.lookup member

end Libraries.json

namespace Libraries.sortedcontainers
open Libraries TypeInfer

/-- `SortedList(xs)` yields a list of `xs`'s element type (it IS a sorted `List`). -/
def sortedcontainersBehaviours : List (String × Behaviour) :=
  open Behaviour in
  [ ("SortedList", listOf 0) ]

/-- Lookup over `sortedcontainersBehaviours`, the enumerable source of truth. -/
def sortedcontainersBehaviour? (member : String) : Option Behaviour :=
  sortedcontainersBehaviours.lookup member

end Libraries.sortedcontainers

namespace Libraries.heapq
open Libraries

/-- Type-only view of `heapq` members — the mutation/keyed-variant codegen names stay in
`heapq/Mapping.lean` (`heapqBehaviour?`); this is what inference reads. `heapify` teaches nothing.
`nsmallest`/`nlargest` return a list of the iterable's elements (`heapq/HeapqDef.lean`). `merge` is
deliberately absent: `heapqBehaviour?` dispatches no such member, so a type here would promise a
translation that does not exist (`TODO.md`). -/
def heapqTypeBehaviours : List (String × Behaviour) :=
  open Behaviour in
  [ ("heappush",         push 0 1),
    ("heappop",          elementOf 0),
    ("heapreplace",      elementOf 0),
    ("heappushpop",      { elementOf 0 with teaches? := (push 0 1).teaches? }),
    ("_heappop_max",     elementOf 0),
    ("_heapreplace_max", elementOf 0),
    ("nlargest",         listOf 1),
    ("nsmallest",        listOf 1)
  ]

/-- Lookup over `heapqTypeBehaviours`, the enumerable source of truth. -/
def heapqTypeBehaviour? (member : String) : Option Behaviour := heapqTypeBehaviours.lookup member

end Libraries.heapq

namespace Libraries
open TypeInfer

/-- Every library's type-only behaviour declarations, as a list so the members stay enumerable
(`Registry.libraryMembers`, and the drift guards in `PALC/Libraries/TestBehaviourSync.lean`). The
codegen twin is `Registry.behaviourTable` (full records, with mutator names). -/
def typeBehaviourTable : List (String × List (String × Behaviour)) :=
  [ ("heapq",       heapq.heapqTypeBehaviours),
    ("itertools",   itertools.itertoolsBehaviours),
    ("collections", collections.collectionsBehaviours),
    -- bisect members carry only codegen behaviour (mutator/keyedVariant), so nothing is declared here.
    ("bisect",      []),
    ("functools",   functools.functoolsBehaviours),
    ("hashlib",     hashlib.hashlibBehaviours),
    ("json",        json.jsonBehaviours),
    ("math",        math.mathBehaviours),
    ("scipy",       scipy.scipyBehaviours),
    ("numpy",       numpy.numpyBehaviours),
    ("sortedcontainers", sortedcontainers.sortedcontainersBehaviours)
  ]

/-- Type behaviour of a qualified library member `mod.member`, for TypeInfer. -/
def memberTypeBehaviour? (moduleName member : String) : Option Behaviour :=
  (typeBehaviourTable.lookup moduleName).bind (·.lookup member)

/-- The libraries a bare (unqualified) name may resolve to, in precedence order — a builtin wins over
all of them. `bisect` is omitted: its bare members contribute no return/teaches type. The codegen twin
is `Registry.bareLibraries`. -/
def bareTypeLibraries : List String := ["itertools", "heapq", "collections", "functools"]

/-- Type behaviour of a bare (unqualified) name — a builtin, or a `from itertools import count`-style
name. The library half is reachable only through `nameTypeBehaviour?`'s import gate; this is the
ungated view, kept as the twin of `Registry.bareBehaviour?` that the drift guards compare. -/
def bareTypeBehaviour? (name : String) : Option Behaviour :=
  (builtinBehaviour? name).orElse fun _ =>
    bareTypeLibraries.findSome? (memberTypeBehaviour? · name)

/-- Type behaviour of a CALLED name. A builtin always wins. A library member is reachable under a
bare name only through an import, which the Python driver resolves scope-aware and stamps on the
node as `library_module`/`library_member` (`libRef?`); without that stamp the name is the program's
own, so the library tables are not consulted — otherwise a user function named `Counter` in a
program that never imported `collections` would be typed as a counting dict and fail to compile. -/
def nameTypeBehaviour? (libRef? : Option (String × String)) (name : String) : Option Behaviour :=
  (builtinBehaviour? name).orElse fun _ =>
    libRef?.bind fun (m, mem) => memberTypeBehaviour? m mem

/-- Return type of a qualified library member, for TypeInfer (`.unknown` → `none`, as before).
Takes ALL the argument types: a member's shape can depend on more than the first (`product(xs, ys)`
joins both elements). -/
def libraryMemberReturn? (moduleName member : String) (args : List TypeInfer.PyType) :
    Option TypeInfer.PyType :=
  match (memberTypeBehaviour? moduleName member).map (·.returns args) with
  | some t => if t == .unknown then none else some t
  | none => none

end Libraries
