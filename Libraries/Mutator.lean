import Lean

namespace Libraries

/-- How a library member mutates an argument in place (by default the FIRST), declared BY the
library so the core code generator can lower it without hardcoding any library's names (the
mutation analogue of `pythonLibraryMap?`). A call `f(x, …)`:
* as a statement lowers to `x := stmtFn x …`;
* as `y = f(x, …)`, when `valueRest?` is set, lowers to `y := valFn x …; x := restFn x …`. -/
structure LibraryMutator where
  stmtFn : Lean.Name
  valueRest? : Option (Lean.Name × Lean.Name) := none
  /-- The argument INDICES `stmtFn` mutates. The default is the first argument alone; a library
  whose member mutates another slot (`shutil.copyfileobj(src, dst)`) declares `mutates := [1]`.
  With several indices `stmtFn` must return them as a right-nested tuple, in this order. -/
  mutates : List Nat := [0]
  /-- `stmtFn` returns `(value, newFirstArg)` rather than the first argument alone, so lowering
  projects it (`.2` for the rebuild, `.1` for the value) instead of calling two functions. This is
  the shape PastaLean's own mutation threading gives a converted mutator, so a library whose
  implementation is a translation needs no wrappers; `valueRest?` is then unused. -/
  paired : Bool := false
  /-- The member GROWS the argument it mutates, so `for x in q` over it must re-read the list as it
  goes (the BFS idiom) instead of iterating a snapshot — the `BuiltinMutator.grows` analogue. -/
  grows : Bool := false

/-- The `(value, rest)` functions to lower `y = f(x, …)` with, if the member yields a value at all.
A `paired` mutator names one function for both halves — the caller projects. -/
def LibraryMutator.valueRestFns? (m : LibraryMutator) : Option (Lean.Name × Lean.Name) :=
  if m.paired then some (m.stmtFn, m.stmtFn) else m.valueRest?

/-- A BUILTIN container method that mutates its receiver in place — the single table every part of
the pipeline consults to answer "does `recv.m(…)` mutate `recv`?". It was previously nine
independent name lists (closure capture, `let mut` preludes, loop/if state threading, the emitted
rebind, the Python driver's two), which had already drifted apart.

Only the NAMES live here: this module is on the Mathlib-free side of the build (the standalone
`typeinfer` binary imports it), and a field holding a checked `` ``pyAppend `` would pull PyAPI and
Mathlib into its closure. The runtime function each name rebuilds with stays in
`PyGens/Calls/CallExpr.lean` (`statementMutatorRebuild?`), which `PALC/PyGens/MutatorTable.lean`
guards against this table. -/
structure BuiltinMutator where
  /-- The accepted positional-argument counts — the guard that keeps a user's `tree.update(i, v)`
  from being lowered as a dict update. -/
  arities : List Nat
  /-- The method also yields a value, so `y = recv.m(…)` needs a `(value, rest)` lowering
  (`valueAndMutateMethod?`) rather than the plain rebind. -/
  paired : Bool := false
  /-- The method GROWS the receiver, so `for x in recv` over it must re-read the list as it goes
  (the BFS idiom) instead of iterating a snapshot. -/
  grows : Bool := false

/-- The builtin in-place mutators, by Python method name. -/
def builtinMutator? (attr : String) : Option BuiltinMutator :=
  match attr with
  | "append"     => some { arities := [1], grows := true }
  | "appendleft" => some { arities := [1], grows := true }
  | "extend"     => some { arities := [1], grows := true }
  | "extendleft" => some { arities := [1], grows := true }
  | "insert"     => some { arities := [2], grows := true }
  | "add"        => some { arities := [1] }
  | "update"     => some { arities := [1] }
  | "discard"    => some { arities := [1] }
  | "remove"     => some { arities := [1] }
  | "clear"      => some { arities := [0] }
  | "reverse"    => some { arities := [0] }
  | "sort"       => some { arities := [0] }
  | "pop"        => some { arities := [0, 1], paired := true }
  | "popleft"    => some { arities := [0], paired := true }
  | "popitem"    => some { arities := [0], paired := true }
  | "setdefault" => some { arities := [2], paired := true }
  | "intersection_update"         => some { arities := [1] }
  | "difference_update"           => some { arities := [1] }
  | "symmetric_difference_update" => some { arities := [1] }
  | _ => none

/-- Every builtin mutator name, for the drift guards and for the Python driver (served over the
`libraryInfo` backend task, so the Python side mirrors no Lean fact of its own). -/
def builtinMutatorNames : List String :=
  [ "append", "appendleft", "extend", "extendleft", "insert", "add", "update", "discard",
    "remove", "clear", "reverse", "sort", "pop", "popleft", "popitem", "setdefault",
    "intersection_update", "difference_update", "symmetric_difference_update" ]

/-- Is `attr` a builtin in-place mutator? -/
def isBuiltinMutator (attr : String) : Bool := (builtinMutator? attr).isSome

/-- Does `attr` grow its receiver (`append`, `extend`, …)? -/
def builtinMutatorGrows (attr : String) : Bool :=
  ((builtinMutator? attr).map (·.grows)).getD false

/-- An iterator with no end. Iterators are modelled as strict `List`s, so these have no runtime
value at all; instead `for x in f(…)` is desugared to `while True` with `x` advanced at the top of
the body (see `unrollInfiniteIter`). A library declares its members here — the constructor names the
*shape* of that advance, and the desugaring supplies it.

* `counter` — `f(start := 0, step := 1)`: `x` starts at `start` and grows by `step`.
* `cyclic` — `f(xs)`: `x` walks `xs` from the top, forever.
* `constant` — `f(x)`: every iteration yields the same value.

Anything used OUTSIDE a `for` header (`islice(count(), 5)`, say) is still unsupported and keeps its
existing error — unrolling is what makes these finite, so there is nothing to unroll into. -/
inductive InfiniteIter
  | counter
  | cyclic
  | constant
  deriving BEq, Repr

end Libraries
