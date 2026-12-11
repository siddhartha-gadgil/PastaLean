import PastaLean.PyGens.Calls.CallExpr

/-!
# The mutator table has exactly one source of truth

`Libraries.builtinMutator?` says WHICH builtin methods mutate their receiver, with what arity, and
whether they grow the receiver; every analysis in the pipeline reads it. `statementMutatorRebuild?`
says which RUNTIME FUNCTION rebuilds the receiver, and has to live where checked `Name` literals are
legal (`Libraries/Mutator.lean` is on the Mathlib-free side of the build). These guards hold the two
halves together, so extending one without the other fails the build instead of drifting apart —
which is how the nine independent lists this table replaced came to disagree.
-/

open Lean PastaLean

-- Every declared mutator either has a rebuild or is a documented exception.
#guard Libraries.builtinMutatorNames.all fun n =>
  (statementMutatorRebuild? n).isSome || statementMutatorExceptions.contains n

-- The exception list names only real mutators — a stale entry is itself drift.
#guard statementMutatorExceptions.all Libraries.isBuiltinMutator

-- `builtinMutatorNames` enumerates `builtinMutator?` exactly, so the Python driver (which is served
-- that list over `libraryInfo`) and the Lean analyses see the same set. A rebuild entry for a name
-- NOT in the table is dead code: the statement path takes its arity from `builtinMutator?`.
#guard Libraries.builtinMutatorNames.all Libraries.isBuiltinMutator

-- A value+mutate method (`valueAndMutateMethod?`) is a declared mutator, marked `paired`.
#guard ["pop", "popleft", "setdefault"].all fun n =>
  ((Libraries.builtinMutator? n).map (·.paired)).getD false

-- Only growing mutators get the re-reading index-`while` lowering of `for x in recv`.
#guard ["append", "appendleft", "extend", "extendleft", "insert"].all Libraries.builtinMutatorGrows

#guard !(["pop", "remove", "clear", "sort", "discard"].any Libraries.builtinMutatorGrows)
