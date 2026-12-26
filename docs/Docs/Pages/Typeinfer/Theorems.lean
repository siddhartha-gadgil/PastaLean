import VersoManual
import PastaLean
import Libraries
import TypeInfer.Theorem
import Docs.Shared

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PastaLean
open TypeInfer TypeInfer.PyType
open Site
open Std.Do

set_option linter.unusedVariables false
set_option verso.code.warnLineLength 500

namespace Docs.Pages.Typeinfer.Theorems

#doc (Manual) "What is proved about TypeInfer" =>
%%%
tag := "typeinfer-theorems"
%%%

Inference folds {lean}`TypeInfer.PyType.join` over the types it observes for a name. The theorems
below establish what that fold is, and they are proved in Lean with no `sorry`. Statements are
shown as Lean elaborates them, so this page cannot drift from the library.

# What they add up to

*`PyType` under `join` is a bounded join-semilattice.* `join` is commutative and associative, and
idempotent on the normalized types, which are the ones it outputs. `unknown` is its bottom and
`any` its top. The practical consequence is that
the fold is order-independent: the type inferred for a name does not depend on the order in which
its uses were visited, so a loop body analysed before or after the loop header gives the same
answer.

*`join` is the least upper bound of the precision order `⊑`, and it is monotone.* Monotonicity is
what makes the fixpoint iteration well-behaved: more information in gives no less information out.

*Widening is sound.* A runtime value admitted by a type is still admitted after that type is
joined with another. Inference therefore never narrows a slot below a value the program can
actually put there; it can only lose precision, ending at `any`.

*`meet` is the dual, and it governs checking rather than inference.* Where `join` combines what a
name is observed to hold, `meet` combines what a name's uses require of it. Committing the meet of
a slot's requirements satisfies every one of those uses.

*The lattice has infinite ascending chains, so termination is not general.* `Optional` nests
without bound, and removing it does not help, since recursive containers over `unknown` nest too.
Termination rests instead on the join-closure of a fixed program, which is finite, and on that
carrier the fixpoint iteration reaches a least fixpoint. Note that this is a statement about each
program, not about the lattice.

# The theorems

Each statement below is checked against the library: the `:=` binds it to the real theorem, so a
rename or a changed statement fails this page's build.

## Bounded join-semilattice

```lean
example : ∀ (a b : PyType), join a b = join b a := join_comm
example : ∀ (a b c : PyType), join (join a b) c = join a (join b c) := join_assoc
example : ∀ (a : PyType), normalized a = true → join a a = a := join_idem
example : ∀ (a : PyType), join unknown a = a := join_unknown_left
example : ∀ (a : PyType), join a any = any := join_any_right
```

## The precision order

```lean
example : ∀ {a b : PyType}, a ⊑ b → b ⊑ a → a = b := le_antisymm
example : ∀ {a b c : PyType}, a ⊑ c → b ⊑ c → join a b ⊑ c := join_le
example : ∀ {a a' b b' : PyType}, normalized a' = true → normalized b = true →
    normalized b' = true → a ⊑ a' → b ⊑ b' → join a b ⊑ join a' b' := join_mono
```

`join_le` is the least-upper-bound property and `join_mono` the monotonicity the fixpoint needs.

## Soundness of widening

```lean
example : ∀ (v : Val) (a b : PyType), HasType v a → HasType v (join a b) := hasType_join_left
example : ∀ (v : Val), ¬ HasType v unknown := not_hasType_unknown
```

## Narrowing, the checking direction

```lean
example : ∀ (a b c : PyType), meet (meet a b) c = meet a (meet b c) := meet_assoc
example : ∀ (v : Val) (a b : PyType), HasType v (meet a b) → HasType v a ∧ HasType v b :=
  hasType_meet
example : ∀ {evidence : List PyType} {t : PyType} {v : Val},
    (Req.ofEvidenceAll evidence).commit? = some t → HasType v t →
    ∀ u ∈ evidence, u ≠ unknown → HasType v u := TypeInfer.hasType_commit
```

`hasType_commit` is the dual of `hasType_join_left`: widening never excludes a value the program
produces, and narrowing never admits a value some use would reject.

## Termination

```lean
example : ∃ f : Nat → PyType, ∀ n, f n ⊑ f (n + 1) ∧ f n ≠ f (n + 1) :=
  lattice_infinite_ascending_chain
example : ∀ (F : PyType → PyType), (∀ a b, a ⊑ b → F a ⊑ F b) →
    ∀ (carrier : Finset PyType), unknown ∈ carrier → (∀ x ∈ carrier, F x ∈ carrier) →
    ∃ k, F (F^[k] unknown) = F^[k] unknown := kt_iteration_reaches_fixpoint
```

The first states that the ascending chain condition fails, which is why the second is phrased over
a `Finset` carrier: a fixed program's join-closure supplies one.

## Certificates

```lean
example : ∀ (ast : Lean.Json) (c : Cert), validate ast c = true → CertSound c := validate_sound
```

An accepted certificate means every slot it commits is backed by the evidence recorded for it.
`TypeInfer/Theorem/Certificate.lean` states the three things acceptance does not mean.

The full development is `TypeInfer/Theorem.lean`, which re-exports ten modules and names the main
result of each.
