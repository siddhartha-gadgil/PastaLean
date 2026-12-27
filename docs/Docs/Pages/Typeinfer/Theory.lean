import VersoManual
import PastaLean
import Libraries
import Docs.Shared

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PastaLean
open Site
open Std.Do

set_option linter.unusedVariables false
set_option verso.code.warnLineLength 500

namespace Docs.Pages.Typeinfer.Theory

#doc (Manual) "Theory" =>
%%%
tag := "typeinfer-theory"
%%%

Inference assigns each Python binder a `PyType`, the element of a lattice, by joining together
everything the program says about that binder until nothing changes.

# Why a lattice

Python's numeric types are ordered by substitutability: a `bool` is usable wherever an `int` is,
and an `int` wherever a `float` is. The language guarantees this, so `True + 1` is `2` and
`1 + 1.5` is `2.5`. A variable assigned an `int` on one line and a `float` on another therefore
has a best single type, `float`, and a list written with both has element type `float` rather
than a union. Lean, by contrast, demands one type per binder. Something has to choose it, and
the choice must be the least type that still admits every value written to the name, because a
larger one loses information the generated code needs.

That is exactly a least upper bound, which is what a lattice supplies. `PyType` is the lattice.
Its elements are the shapes PastaLean can emit — `int`, `bool`, `str`, `float`, the type of
`None`, `list`, `set`, `tuple`, `dict`, `Optional`, a user class, and a function type — plus two
that are not Python types at all:

* `unknown`, the bottom. Nothing is known about the binder *yet*. Every slot starts here.
* `any`, the top. What is known is contradictory: `int` on one path and `str` on another. This
  is the signal to box the value as `PyAny` at run time.

# Join: the least type holding every value

`join` merges two facts about the same slot. Learning something beats knowing nothing, agreement
changes nothing, the numeric tower widens, and a genuine conflict reaches the top.

```text
join unknown int               = int
join int int                   = int
join int bool                  = int
join int float                 = float
join int str                   = any
join (list int) (list unknown) = list int
```

Containers recurse element by element, so a list of ints joined with a list of nothing-known is
a list of ints. Tuples and function types recurse pointwise when their arities match and go to
`any` when they do not. `None` joined with `T` is `Optional[T]`, and `Optional[Any]` collapses
to `Any`, since a nullable dynamic value is already a dynamic value. That collapse is not
cosmetic: without it `join` is not associative at the junction where `None` meets a conflict,
and the fixpoint would then depend on the order in which assignments were merged.

The type of a name is `joinAll` over its evidence, folding `join` from `unknown`. Because `join`
only ever climbs the lattice, repeating the fold can never undo a conclusion, and the lattice is
shallow, so the climb stops.

# Meet: what the uses demand

Values flowing into a slot are evidence, and they combine with `join`. Uses of a slot are
requirements, and they combine the other way: a parameter used as an `int` and also as a `float`
must be `int`, since an `int` satisfies both uses and a `float` does not. That is `meet`, the
dual operation, narrowing down the same tower with `any` as its identity and `unknown` as its
absorbing element.

The two directions cannot share a bottom. Requirements need one point for "nothing required yet"
and another for "these requirements cannot all be met", and `PyType` has only one bottom. So the
checker works in `Req`, which is `Option PyType`: `none` is the neutral element, `some t` is
"must be `t`", and `some unknown` is the contradiction a checker reports instead of boxing.
`Req.narrow` is `meet` lifted over that extra point, and it inherits commutativity,
associativity and idempotence, so a slot's verdict does not depend on the order its uses are
visited in.

# The fixpoint inside a function

Reading a type off one expression is not enough; the fact learned on one line has to reach every
other use of the name. `inferFunction` seeds an environment and then walks the whole body
repeatedly, each pass joining in what the statements teach, until a pass changes nothing. The
seeds have a fixed precedence, weakest to strongest: body usage, then the enclosing scope's
captures, then types hinted by call sites, then written annotations. An explicit local
annotation is sticky across the whole reflow.

This is what types the accumulator pattern, where the literal is empty and the element type only
appears later. In `out = []` there is nothing to go on; `out.append(i * 2)` supplies the element
type, and the binder is ascribed `List Int`. Without that ascription Lean defaults the empty
list's element type and then fails on the append.

The reflow is capped at eight passes. The cap is a floor rather than an approximation: the
lattice is shallow enough that two passes suffice in practice, and a monotone climb up a lattice
of bounded height cannot need more than its height.

# The fixpoint across the call graph

A type learned in one function is useful in another. If `make_pairs` appends ints to a list and
returns it, then `data = make_pairs(5)` should be a `list[int]` even though nobody annotated the
return. `collectSigs` runs before the per-function work and iterates over the whole module: each
round re-infers every function body, records its return type, and refines each callee's
parameter types from the arguments it is called with. Class methods join the same table, keyed
by class and method name, so a method's parameters are refined from call sites like a free
function's, and inherited members are copied down to a subclass that does not override them.

Because a function may return another function's result, one round is not enough, and the loop
runs again. It stops as soon as a round changes nothing, and at most six rounds are taken. Each
module is inferred in one round trip to the Lean backend; the Python side only ferries the JSON.

# Where a single type does not exist

Some values genuinely have no static type. A function returning a string on one branch and a
number on another joins to `any`, and the value is boxed as `PyAny`, a runtime type that holds
any Python value. The program still compiles and still agrees with CPython, but a boxed value
cannot be reasoned about by the prover, so boxing is a last resort rather than a default.

A narrower case is a name whose type genuinely changes partway through a function. `ssaModule`
is a backend stage that runs over every file, between desugaring and inference, but its effect
is confined to that case: it versions a name — `x`, then `x'v1`, `x'v2` — only at a reassignment
that changes the type, and leaves every same-type reassignment alone, so counters and
accumulators keep their single `let mut` binding. A widening within the numeric tower does not
count as a change, nor does `x = None` followed by `x = v`, which is an `Optional` rather than a
new type. Each version is then typed concretely on its own, which is what keeps the name out of
`PyAny`.

# What is proved

The engine is written in Lean, so its core laws are theorems rather than tests. `Theorem/`
proves, on the real `join` and `consistent` the engine runs, that `unknown` and `any` are the
identities and the absorbing element, that `join` is commutative and associative, that it is the
least upper bound of the induced precision order, and that it is monotone. Monotonicity is what
makes the reflow a least fixpoint by Knaster–Tarski, hence unique and terminating. Gradual
typing's consistency relation for `PyAny` is proved reflexive, symmetric and *not* transitive,
which is what separates consistency from subtyping.

Some limits are worth stating plainly. Idempotence and reflexivity hold for *normalized* types,
those with no `Optional[Any]` subterm; this is a fact about the lattice rather than a gap, since
the engine collapses `Optional[Any]` to `Any` by construction. And semantic soundness — that an
inferred type never lies about the values the program produces — is proved over a small model
whose value type has no inhabitant for `set`, `dict`, `tuple` or closures, so the claim about
those lattice elements is vacuous. Widening that model is the deepest piece still open.
