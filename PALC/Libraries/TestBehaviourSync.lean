import Libraries

/-!
# The library registry's two views may not drift apart

A library member is declared in up to three places: `Registry.libraryMemberTable` (which Lean
function it lowers to), `Registry.behaviourTable` (the codegen `Behaviour`, which is where a
`mutator` or `keyedVariant` must live because it carries a checked `Lean.Name`), and
`TypeBehaviour.typeBehaviourTable` (the Mathlib-free half the inference engine reads). Nothing used
to tie them together — the divergence the audit found in `heapq` was caught by hand.

These guards hold the views together. They are possible at all only because every table is now a
`List`, so its members can be enumerated.
-/

open Libraries

namespace PALC.BehaviourSync

/-- Argument lists to compare two `returns` functions on. A `Behaviour` is extensional in its
arguments, so agreeing on this spread is what "the two records say the same thing" means here. -/
private def probes : List (List TypeInfer.PyType) :=
  [ [], [.int], [.str], [.float],
    [.list .int], [.list .str, .str], [.list (.list .int), .int],
    [.dict .str .int, .str], [.set .int, .int], [.list .int, .list .str] ]

/-- Do the codegen and inference records of one member agree on everything inference can see?
`mutator`/`keyedVariant` are excluded: the type view never carries them (they hold checked names). -/
private def agree (a b : Behaviour) : Bool :=
  probes.all (fun p => a.returns p == b.returns p)
    && a.teaches? == b.teaches?
    && a.infiniteIter == b.infiniteIter
    && a.cmpKeyWrapper == b.cmpKeyWrapper
    && a.constructsObject == b.constructsObject

/-- Every `(module, member)` pair declared anywhere in the registry. -/
private def declared : List (String × String) :=
  (libraryMembers.flatMap fun (m, names) => names.map ((m, ·))) ++
  (typeBehaviourTable.flatMap fun (m, entries) => entries.map fun (n, _) => (m, n))

/-- Members whose `pythonLibraryMap?` entry carries no `Behaviour` in either view, with the reason.

This is report item 4's check. It fails usefully: a NEW member added to a library that does declare
behaviours has to say what it returns, or appear here. Every entry below is one of three kinds —
a module constant rather than a callable, a shape the Lean shim's own type already fixes, or a
genuine gap (marked). Six modules declare no behaviour at all and are listed wholesale. -/
private def noBehaviourAllowed : List String :=
  -- Modules with no `Behaviour` declarations at all. Every member of these infers as `.unknown`
  -- (audit §4.4 / B.7). `numpy` is deliberate: its shims always return `Float`, never the caller's
  -- `ℚ`, so pinning a return type would clash with the shim in exact mode (see `numpyBehaviours`).
  -- The other five are a real inference gap, not a decision.
  ["re", "random", "operator", "string", "pandas", "passta", "numpy"].flatMap (fun m =>
    ((libraryMembers.lookup m).getD []).map (m ++ "." ++ ·)) ++
  -- Module CONSTANTS, not callables: they have a value, not a return shape.
  ["math.pi", "math.e", "math.tau", "math.inf", "math.nan"] ++
  -- `defaultdict` types from its factory ARGUMENT's name, not from a type, so it stays in the
  -- engine's `builtinReturn` (see `collectionsBehaviours`).
  ["collections.defaultdict"] ++
  -- itertools members whose result type Lean reads straight off the shim's signature.
  ["itertools.compress", "itertools.groupby", "itertools.batched", "itertools.tee",
   "itertools.islice"] ++
  -- Typed by the engine's own arm (`TypeInfer/Rules.lean`), which reads `reduce`'s callback.
  ["functools.reduce"] ++
  -- GAP: mapped, but absent from `scipyBehaviours`, so it infers `.unknown` (audit §4.4).
  ["scipy.odeint"]

/-- Mapped members that mutate their argument in Python and declare NO `mutator`, so codegen lowers
the call to a discarded `let _ := …` and the mutation is lost (audit §1.2, §1.3; `random.shuffle` is
differential-verified). Each is a BUG, not an exemption: fixing one must delete its entry, and the
guard below fails if the entry goes stale. -/
def knownMissingMutators : List String := ["random.shuffle", "numpy.put"]

end PALC.BehaviourSync

open PALC.BehaviourSync

/-! ### The codegen and inference records of a member may not contradict each other.

A member may legitimately appear in one view only — `heapq.heapify` carries a `mutator` and no type
at all, and every `bisect` member carries only codegen fields, which is why
`typeBehaviourTable` maps `bisect` to the empty list. So this guards NON-CONTRADICTION: where both
views declare a member, they must say the same thing. -/

#guard declared.all fun (m, n) =>
  match memberBehaviour? m n, memberTypeBehaviour? m n with
  | some a, some b => agree a b
  | _, _ => true

-- `bisect` is the documented one-sided case; assert it stays the only one by keeping its type side
-- genuinely empty rather than quietly re-populated.
#guard ((typeBehaviourTable.lookup "bisect").getD []).isEmpty

/-! ### The bare-name chains of the two views agree.

`bareBehaviour?` (codegen) and `bareTypeBehaviour?` (inference) walk their own library lists. They
differed at HEAD — the type chain omitted `bisect` — with no comment saying which was right. -/

#guard bareTypeLibraries.all bareLibraries.contains
#guard bareLibraries.filter (!bareTypeLibraries.contains ·) == ["bisect"]
#guard bareLibraries.all fun m => (libraryMembers.lookup m).isSome

-- No bare name may be claimed by two libraries: `bareBehaviour?` resolves first-wins, so a
-- collision would silently hand one library's member to another.
#guard
  let claims := bareLibraries.flatMap fun m => ((libraryMembers.lookup m).getD []).map ((m, ·))
  claims.all fun (m, n) => !(claims.any fun (m', n') => n' == n && m' != m)

/-! ### Every mapped member carries a `Behaviour`, or is a listed, explained exception. -/

#guard libraryMembers.all fun (m, names) => names.all fun n =>
  (memberBehaviour? m n).isSome || (memberTypeBehaviour? m n).isSome
    || noBehaviourAllowed.contains (m ++ "." ++ n)

-- A stale exemption is itself drift: every name above must still be a mapped member.
#guard noBehaviourAllowed.all fun q =>
  match q.splitOn "." with
  | [m, n] => ((libraryMembers.lookup m).getD []).contains n
  | _ => false

/-! ### Mutators. -/

-- Each known gap is still a gap. Declaring the missing `mutator` fixes the bug and fails this
-- guard, which is the prompt to delete the entry.
#guard knownMissingMutators.all fun q => !libraryMutatorMembers.contains q

-- `libraryMutatorMembers` is exactly the members whose `Behaviour` carries a `mutator`.
#guard libraryMutatorMembers.all fun q =>
  match q.splitOn "." with
  | [m, n] => ((memberBehaviour? m n).bind (·.mutator)).isSome
  | _ => false

#guard libraryMutatorMembers.length ==
  (behaviourTable.flatMap fun (_, es) => es.filter fun (_, b) => b.mutator.isSome).length

