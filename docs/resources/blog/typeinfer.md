---
title: "TypeInfer: The Types Python Never Wrote"
description: "Lean needs a type for every binder and Python supplies almost none. How PastaLean's inference engine recovers them, which of its laws are machine-checked, and why every verdict ships with a certificate you can re-check."
date: 2026-10-29
seoTitle: "TypeInfer: recovering Python's missing types for Lean, with machine-checked laws | Anirudh Gupta"
seoDescription: "Lean needs a type for every binder and Python supplies almost none. How PastaLean's inference engine recovers them, which of its laws are machine-checked, and why every verdict ships with a certificate you can re-check."
datePublished: 2026-10-29
series:
  name: "Building PastaLean"
  part: 2
  total: 3
crossPost: false
---

[Part 1](/blogs/pastalean-proving-python-correct/) was about a deterministic translator from Python
to Lean 4, and about one rule: do not trust what you cannot check. A translation you cannot
reproduce is not evidence, so the translator is a fixed tool rather than a model.

This post is about the stage of that translator that turned into a project of its own. Lean needs a
type for every binder, and Python supplies almost none.

## Every type you fail to recover is a proof you cannot write

Part 1 showed why `def add(a, b)` has nowhere to go in Lean, and why Python's own annotations do not
rescue it — a hint is evidence about intent, not a fact about the program. Start instead from what
a missing type costs, because it is more than tidiness.

When a slot gets a real type — `Int`, `List Int`, `ℚ` — the generated Lean inherits everything Lean
and Mathlib know about that type. `omega` closes goals about integer arithmetic. `ring` normalises
polynomial identities. `simp` draws on Mathlib's whole body of `List` lemmas. None of this has to
be arranged; it follows from the type.

When a slot has no recoverable type, the value becomes `PyAny`, a tagged union carrying its type at
run time — PastaLean *boxes* it. The program still translates and still runs, correctly. What it loses
is the algebra. `PyAny` is a type with one `+` defined by case analysis on constructors, and no
lemma in Mathlib is stated about it, so `ring` has nothing to say and `omega` does not apply. A
boxed program is translated but close to unprovable.

Inference quality converts directly into proof reach. That is why an inference engine of this size
lives inside a transpiler at all.

## The lattice

Every slot gets a `PyType`, drawn from this:

```lean
inductive PyType where
  | unknown                            -- ⊥ : nothing known yet
  | any                                -- ⊤ : conflicting evidence; box it
  | int | bool | str | float | none
  | list  (elem : PyType) | set (elem : PyType)
  | tuple (elems : List PyType) | dict (key val : PyType)
  | opt   (inner : PyType)             -- Optional[T]
  | cls   (name : String)              -- a user class, e.g. TreeNode
  | fn    (args : List PyType) (ret : PyType)
```

The two ends carry the weight. `unknown` is the bottom: not "a type called unknown", but *no
constraint recorded yet*. `any` is the top: evidence that cannot be reconciled, so the value is
boxed. Everything interesting happens in between, and the engine's job is to keep values out of both
ends — out of `unknown` because a binder needs something, out of `any` because `any` costs you the
proof.

Merging two pieces of evidence is a **join**: the least type that covers both. Writing $\sqcup$ for
it, a slot starts at $\bot$ and climbs as the analysis learns things:

$$T_{\text{slot}} \;=\; \bigsqcup_i T_i \qquad \text{over every use } i \text{ of the slot}$$

### Why the numeric types are ordered rather than flat

The obvious design is a flat domain: distinct types are incomparable, so joining two different ones
goes straight to $\top$. It is wrong for Python, and the reason is that Python promotes silently.

`True + 1` is `2`. `[5, 2.5]` is a list of floats, not a list of "either". A flat join would send
`int ⊔ float` to $\top$, and because the element type of a container is part of its type, boxing the
element boxes the list — so one `2.5` in a list of a thousand integers costs you the algebra on all
thousand.

So the join widens along Python's own tower:

$$\mathtt{bool} \;<\; \mathtt{int} \;<\; \mathtt{float}$$

`int ⊔ float = float`, and the smaller operand gets a coercion inserted at the boundary. The
container keeps a concrete element type. The widening is sound rather than merely convenient,
because the tower is a real subtyping chain *at the value level*: every Python `bool` genuinely is
an `int`, and every `int` genuinely is a `float`.
That is one of the facts proved about the engine rather than assumed by it.

<svg viewBox="0 0 660 300" role="img" aria-labelledby="lat-t lat-d" style="width:100%;height:auto;font-family:ui-sans-serif,system-ui,sans-serif">
  <title id="lat-t">The PyType lattice, and the two directions of travel</title>
  <desc id="lat-d">A lattice with unknown at the bottom and any at the top. Between them sit the numeric tower bool, int, float as a vertical chain, alongside str, list of alpha, and a user class as siblings. Inference joins upward from unknown toward any; checking meets downward from any toward unknown. Reaching any means the value is boxed and loses its algebra.</desc>
  <defs>
    <marker id="lah" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
      <path d="M 0 0 L 10 5 L 0 10 z" fill="currentColor"/>
    </marker>
  </defs>
  <g style="color:var(--line,#64748b)" stroke="currentColor" fill="none" stroke-width="1.3">
    <path d="M 290 258 L 150 236"/><path d="M 290 258 L 290 190"/>
    <path d="M 290 258 L 400 190"/><path d="M 290 258 L 516 190"/>
    <path d="M 150 212 L 150 192"/><path d="M 150 168 L 150 148"/>
    <path d="M 150 124 L 272 92"/><path d="M 290 166 L 290 92"/>
    <path d="M 400 166 L 308 92"/><path d="M 516 166 L 320 92"/>
  </g>
  <g stroke="var(--line,#64748b)" stroke-width="1.3">
    <rect x="246" y="58" width="88" height="30" rx="6" fill="#fef3c7"/>
    <rect x="112" y="212" width="76" height="26" rx="5" fill="#fff"/>
    <rect x="112" y="166" width="76" height="26" rx="5" fill="#fff"/>
    <rect x="112" y="120" width="76" height="26" rx="5" fill="#fff"/>
    <rect x="252" y="166" width="76" height="26" rx="5" fill="#fff"/>
    <rect x="356" y="166" width="88" height="26" rx="5" fill="#fff"/>
    <rect x="472" y="166" width="88" height="26" rx="5" fill="#fff"/>
    <rect x="240" y="258" width="100" height="30" rx="6" fill="#f5f5f4"/>
  </g>
  <g fill="var(--ink,#0f172a)" text-anchor="middle" font-size="13">
    <text x="290" y="78" font-weight="600">any &#8868;</text>
    <text x="150" y="230">bool</text><text x="150" y="184">int</text><text x="150" y="138">float</text>
    <text x="290" y="184">str</text><text x="400" y="184">list &#945;</text><text x="516" y="184">cls C</text>
    <text x="290" y="278" font-weight="600">unknown &#8869;</text>
  </g>
  <g fill="var(--muted,#64748b)" font-size="11.5" text-anchor="middle">
    <text x="290" y="42">conflicting evidence &#8212; boxed as PyAny, loses its algebra</text>
    <text x="68" y="178" text-anchor="start" font-style="italic">Python&#8217;s</text>
    <text x="68" y="192" text-anchor="start" font-style="italic">tower</text>
  </g>
  <g style="color:var(--amber,#b45309)" stroke="currentColor" fill="none" stroke-width="1.5">
    <path d="M 614 250 L 614 110" marker-end="url(#lah)"/>
  </g>
  <g fill="var(--amber,#b45309)" font-size="11.5">
    <text x="596" y="272" text-anchor="middle">join</text>
    <text x="656" y="186" text-anchor="end">inference</text>
    <text x="656" y="200" text-anchor="end">climbs</text>
  </g>
  <g style="color:var(--muted,#64748b)" stroke="currentColor" fill="none" stroke-width="1.5">
    <path d="M 36 110 L 36 250" marker-end="url(#lah)"/>
  </g>
  <g fill="var(--muted,#64748b)" font-size="11.5">
    <text x="36" y="100" text-anchor="middle">meet</text>
    <text x="8" y="276">checking narrows</text>
  </g>
</svg>

## How the inference actually runs

Three nested layers: a transfer function per statement, a fixpoint per function body, a fixpoint per
module over signatures.

```text
INFER_MODULE(m):
  (sigs, params) ← signatures of every function and method in m
  repeat up to 6 times:                       -- outer fixpoint over the module
      for each call site f(a):  params[f] ← params[f] ⊔ typeof(a)
      for each function f:      sigs[f]   ← sigs[f]   ⊔ INFER_FUNCTION(f).return
      copy base-class members to subclasses that do not override
      stop early if nothing changed

INFER_FUNCTION(f):
  env ← usage(f) ⊔ captures(f) ⊔ callSiteHints(f) ⊔ annotations(f)
  repeat up to 8 times:                       -- inner fixpoint over the body
      env' ← fold APPLY over every statement of body(f)
      env' ← learn from reads, dict methods and comprehension targets
      if env' = env: break
      env ← env'

APPLY(env, s):                                -- the transfer function
  x = e         ⇒ env[x] ← env[x] ⊔ TYPEOF(env, e)
  x.append(e)   ⇒ env[x] ← env[x] ⊔ list(TYPEOF(env, e))
  for x in e    ⇒ env[x] ← env[x] ⊔ elem(TYPEOF(env, e))
  if/while/try  ⇒ fold APPLY over each branch, then join the branches
  return e      ⇒ record TYPEOF(env, e) as f's return type
```

**Types cross function boundaries in both directions.** Return types flow outward to call sites;
argument types at every call site are joined back into the callee's parameters. Recovering a
parameter type is why the outer loop exists at all: for an *unannotated* parameter the call sites
are the only route, because nothing inside
`def add(a, b)` says what `a` is. The evidence is at the places that call it, possibly in another
file.

**The four seeds have a fixed precedence**, weakest first: body usage, then enclosing captures, then
call-site hints, then annotations the programmer wrote. An annotation you wrote is never overridden
by something the engine worked out. The ordering encodes whose evidence wins, which is why adding
one type hint at an ambiguous spot steers the translation reliably instead of being a suggestion
the engine might ignore.

A join can also be the wrong tool. If a variable is rebound at a different type —

```python
x = "5"
x = int(x)      # one Lean binder cannot be both str and Int
```

— then joining gives $\top$ and boxes a variable that was never actually ambiguous. So an SSA pass
versions the variable at those points, and each version gets its own concrete type. Only when a
value genuinely has no single type does the join reach $\top$ and the value get boxed.

## It terminates because the working set is finite, not because the lattice is

The usual argument for a dataflow analysis is: the lattice has finite height, every step climbs, so
it stops. That argument is **false here**, and the engine's proofs say so explicitly.

`PyType` admits unbounded ascending chains. Nesting `Optional` is enough:

$$\mathtt{int} \;<\; \mathtt{opt\;int} \;<\; \mathtt{opt\,(opt\;int)} \;<\; \cdots$$

and dropping `Optional` does not help, because any recursive container does the same thing:

$$\bot \;<\; \mathtt{list}\,\bot \;<\; \mathtt{list\,(list}\,\bot) \;<\; \cdots$$

Both of these are theorems in the repository rather than remarks — `lattice_infinite_ascending_chain`
and `opt_free_infinite_ascending_chain`. Proving them stops anyone from later "simplifying" the
termination argument into something untrue.

What actually forces the iteration to stop is the **working set**, not the domain. A fixed program
mentions finitely many types, and `join` never introduces a head constructor or a class name that
was not in one of its inputs. So the analysis stays inside a finite set of types closed under
`join`, and Kleene iteration over any such finite carrier reaches the least fixpoint. That is
`kt_iteration_reaches_fixpoint`.

The iteration counts in the pseudocode — 6 and 8 — follow from this. They are caps, not convergence
tests: a floor on how far the analysis is allowed to climb, not an approximation of where it would
have stopped. Over the 165-file test corpus the inner loop settles in about two passes.

## What is machine-checked, and what that buys

The engine is a monotone dataflow fixpoint over a type lattice, and the literature on that shape
(Cousot's abstract interpretation, Siek and Taha's criteria for gradual typing) is specific about
what such an analysis must satisfy. So the requirements were taken from the literature and each one
proved in Lean, with no `sorry`: 160 results across the ten files of `TypeInfer/Theorem/`, which the
test suite re-elaborates on every run, so a change to the lattice that breaks a law fails the build
instead of quietly degrading the output.

Five of them carry the weight:

- **The domain is a bounded join-semilattice and `join` is its least upper bound.** This is what
  makes the fixpoint well defined and independent of the order evidence arrives in. Without it,
  "the inferred type" is not a function of the program; it is a function of the traversal.
- **Widening is sound.** `hasType_join_left`: if a value has type $a$, it has type $a \sqcup b$.
  Climbing the lattice never excludes a value the program can actually produce. This is the
  inference form of Milner's *well-typed programs do not go wrong*, and the one that would make the
  translation unsafe if it failed.
- **The denotation is faithful.** Soundness is only as meaningful as the model it is stated over, so
  the model is pinned down too: $\top$ admits every value and $\bot$ admits none, so `unknown`
  really is the absence of information rather than a type something inhabits. And the numeric tower
  is proved a subtyping chain at the *value* level — `hasType_bool_int`, `hasType_int_float` — which
  is what makes the widening above legitimate rather than merely convenient.
- **Gradual-typing consistency is reflexive and symmetric and *not* transitive.** The last part is
  the point. Non-transitivity is exactly what separates gradual typing from subtyping, and proving
  it means the dynamic type behaves as gradual typing requires instead of collapsing into an order.
- **Coercions are total.** Every (expected, actual) pair reaches its slot by one of five routes:
  exact match, `bool`→`int`, `int`→`float`, unwrapping an `Optional`, or boxing. No value is left
  with no way in.

These are proved on the functions the engine actually runs — the real `join`, recursing over the
real element lists of `tuple` and `fn` — not on a tidied-up model of them. Because those functions
use size-based rather than structural recursion, the proofs have to supply their own induction
principle.

Two caveats fall out of the proofs instead of being worked around, and they bound what the above
means. The value model has **no inhabitant for `set`, `dict`, `tuple` or `fn`**, so soundness at
those heads is vacuously true; the content of the theorem is the scalars, `None`, classes, and the
`list` and `Optional` congruences. And idempotence is stated for *normalized* types, those with no
`Optional[Any]` subterm, because `opt any` and `any` denote the same type while being distinct terms
— a nullable dynamic value already is a dynamic value.

## Checking runs the same evidence backwards

Inference asks what type a slot *has*. Checking asks whether the slot's uses can be satisfied **at
all**, and whether they agree with a type the programmer wrote. For a verification pipeline the
second question matters as much as the first: an annotation the body contradicts produces Lean that
elaborates against a type the program never respects, and a proof about that definition is a proof
about the wrong program.

The two judgments read identical evidence and combine it in opposite directions:

| | combines with | because |
|---|---|---|
| **Inference** | join, $\sqcup$ | a value *widens* what a slot may hold |
| **Checking** | meet, $\sqcap$ | a use *narrows* what a slot can be |

The requirement domain is `Req = Option PyType`, and the naming inverts in a way worth pausing on.
In the inference lattice `unknown` is $\bot$: *nothing known yet*. Under meet, the bottom is instead
*nothing possible* — so the same element that meant "no information" when joining means
"no type satisfies these uses" when meeting. `none` is the new neutral element, "nothing required".
`meet` is lifted over that extra point and the result proved a bounded meet-semilattice. The payoff is `hasType_commit`: committing the meet of a slot's requirements
satisfies every single one of its uses. So a verdict's independence from the order the uses were
read in is a theorem, not a property of how the traversal happens to be written.

What makes this find real bugs is that it looks at *local variables*, not just signatures:

```python
def mangle(items):
    buf = items[0]
    k = buf.isalpha()   # buf must be a str
    m = buf << 1        # ... and an int. No type is both.
```

```text
real_conflict.py:2:5: error: unsatisfiable constraints
  mangle.buf: one use requires String (python: str), another requires
  Int (python: int); no type satisfies both
```

Nothing in the signature or any annotation mentions `buf`. A pass that judges only a function's
boundary — its parameters, its return, the arguments at its call sites — has no slot to hang this
on, which is exactly what PastaLean's own diagnostics pass used to be. Across the 165 files of the test corpus, local variables are 884 of 1,910 slots — the
largest category, and until this work PastaLean looked at none of them.

A slot gets one of five verdicts under one of two judgments:

| Judgment | Verdict | What it asserts |
|---|---|---|
| by its uses | `commits` $t$ | the uses narrow to exactly $t$ |
| by its uses | `unconstrained` | no use constrained the slot |
| by its uses | `conflict` $a$ $b$ | two uses no single type satisfies |
| against a declared $T$ | `agrees` | every requirement is consistent with $T$ |
| against a declared $T$ | `rejects` $a$ $b$ | a requirement contradicts $T$ |

## The certificate: a verdict you can re-check without the engine

"This file has no type error" is a claim. Taken from a 7,100-line engine — `TypeInfer/` minus its
theorem layer — it is a claim you accept on faith, and the whole premise of this series is that you should not have to.

So the checker writes a **certificate**: one JSON document per file naming every slot it judged, the
requirements it weighed there, and the verdict it reached.

```json
{ "slot": "buf", "scope": "mangle", "kind": "local-var", "line": 2, "col": 5,
  "verdict":  { "verdict": "conflict", "expected": "str", "actual": "int" },
  "judgment": { "judgment": "uses" },
  "evidence": [ { "origin": "body-use", "req": "str" },
                { "origin": "body-use", "req": "int" } ] }
```

One asymmetry is what makes this affordable. **Producing** a certificate needs the whole engine: the
fixpoint, the interprocedural pass, the stamper. **Checking** one needs none of it, because every
judgment is a total function of the slot's recorded evidence — so replaying that function on the
record either reproduces the recorded verdict or refutes it. No fixpoint, no imports, no solver.

The validator is **280 lines** and imports only the requirement algebra and the annotation reader.
Keeping that import list short is the file's stated invariant. So the trusted base for "this module
has no type error" is that file plus the algebra it rests on — a few hundred lines — instead of
seven thousand.

Two theorems say what accepting a certificate means. Both are `sorry`-free and rest on `propext`,
`Classical.choice` and `Quot.sound` alone — no `native_decide`, no axioms of our own:

- `validate_sound` — wherever an accepted certificate says a slot's uses narrow to $t$, every
  runtime value of type $t$ satisfies every one of those uses.
- `validate_error_sound` — every reported error between two scalar types is a *real* error: no
  runtime value inhabits both types.

Each is proved once, and every accepted certificate is an instance of it — nothing is proved per
file, which is why the scheme runs over tens of thousands of them.

`validate_error_sound` is a value-level impossibility claim, not a disagreement with your
annotation. The pair of types the checker printed cannot both describe any value, so there is no
program for which the complaint is a false alarm.

### What the certificate does not say

Three limits.

The recorded evidence is **taken as given**. A requirement read off a use cannot be traced back to
the expression that produced it, because the usage pass returns a bare list of types with no
positions attached. So the theorem covers "given this evidence, that verdict follows", not "this
evidence is what the program actually says". The certificate records a separate, *checked but not
proved*, grounding pass for that; closing the grounding gap means threading a rule identifier and a
position through the pass and then proving the rule table, which is larger than the validator itself.

`HasType` is a **model** of Python's values, not Python. With no inhabitant for `set`, `dict`,
`tuple` or closures, `validate_error_sound` is stated over the scalars.

And **certificates cover checking, not inference.** The type facts the benchmarks below score carry
no evidence today, because evidence would have to be threaded through the fixpoint, the
interprocedural pass and the stamper, none of which currently records *why* it wrote a type. The
machine-checked claims apply to the verdicts, not to the inference results.

## The numbers

Three benchmarks, measuring three different things.

**Per file.** TypeEvalPy treats every ground-truth annotation as one fact keyed by source location
and scores exact matches. On the autogen set — 5,453 snippets, 77,268 facts — `TypeInfer` leads
every tool on TypeEvalPy's own leaderboard. The current production checkers are not on that board;
they were run separately, and are the comparison further down.

| Tool | Return | Param | Var | Matched | Match |
|---|---|---|---|---|---|
| **TypeInfer** | **16,220** | **404** | **39,560** | **56,184** | **72.7%** |
| HeaderGen | 14,086 | 346 | 36,370 | 50,802 | 65.7% |
| Jedi | 13,160 | 0 | 15,403 | 28,563 | 37.0% |
| Scalpel | 15,383 | 171 | 18 | 15,572 | 20.2% |
| Type4Py | 3,143 | 38 | 2,243 | 5,424 | 7.0% |

That is 5,382 facts ahead of HeaderGen, the previous static leader, while producing one
deterministic type per fact with no model and no sampling. Returns are **90.1%**, because a return type is pinned by the body you are
already reading. Parameters are **45.1%** and are the hardest category for *every* tool on that
board, for the mirror-image reason: the evidence is at the call sites, and nothing inside the
function states it. Against the current production checkers the picture splits, and it should be
said plainly — pyrefly recovers more *variable* types and takes the overall total, 78.6% to 72.7%,
while `TypeInfer` leads on returns and parameters, which are the two a transpiler needs.

**Per repository.** Both TypeEvalPy sets are single-file, so neither exercises inference across
imports — and a parameter's type usually has to cross a file boundary to be recovered at all.
TypyBench strips the annotations from 50 real projects (67,897 slots) and scores graded similarity
between the inferred and true type trees:

| Tool | TypeSim | Exact | Cover | Time | Peak memory |
|---|---|---|---|---|---|
| **TypeInfer** | **0.284** | **0.249** | **0.380** | **135 s** | 0.70 GiB |
| pyrefly | 0.243 | 0.236 | 0.281 | 228 s | 3.09 GiB |
| pyre | 0.239 | 0.228 | 0.272 | 259 s | 1.84 GiB |
| pytype | 0.158 | 0.137 | 0.208 | 2,015 s | 1.27 GiB |
| hityper | 0.105 | 0.084 | 0.168 | 11,652 s | **0.19 GiB** |

Read those first three columns relatively, not absolutely: 1.0 would mean reproducing the entire
type tree exactly, and every tool on this benchmark scores low, because recovering a full annotation
from stripped real-world code is hard for all of them. What the table ranks is which tool gets
closest.

`TypeInfer` leads every accuracy column and is also the fastest. The speed comes from what the engine does not do: it never loads Mathlib, starts in 30
milliseconds, and runs thousands of files as independent tasks inside one process. The memory
follows from the same thing — inference needs a small read-only table of module signatures, which
its workers share, where the checkers each load a full type-checking state per worker.

**Finding seeded errors.** Accuracy on recovery says nothing about whether the checker catches
mistakes. Part 1 quoted the headline — 169 of 204 seeded errors caught, no false alarms — so here is
how it is measured and where it is weaker than it looks. Recall is differential: flip one annotation
in known-good code to seed a single type error, and credit a tool only when it flags the mutant
**and** leaves the untouched original alone. Nothing is scored for pre-existing noise.

| Tool | Seeded errors caught (of 204) | False alarms on the untouched originals | Time |
|---|---|---|---|
| **PastaLean** | **169 (82.8%)** | **0 (0.0%)** | 0.8 s |
| ty | 149 (73.0%) | 47 (23.0%) | **0.1 s** |
| pyright | 143 (70.1%) | 54 (26.5%) | 5.5 s |
| pyrefly | 140 (68.6%) | 56 (27.5%) | 0.5 s |
| zuban | 132 (64.7%) | 42 (20.6%) | 1.6 s |
| mypy | 119 (58.3%) | 80 (39.2%) | 1.5 s |

One caveat belongs with that zero, because the two columns are not equally protected. The originals
are PastaLean's own test corpus — the files its filters were written against — so the second column
has home advantage. The differential rule protects the *caught* column from that advantage; it does
not protect the *flagged clean* one.

**Precision at scale.** So precision is measured somewhere with no home advantage at all: 158
`mypy_primer` projects, every file of which already type-checks in its own CI. Every diagnostic
there is a candidate false positive. It raises **294 diagnostics over 68,542 files read** — 4.29
per thousand, at 29 files per second.

And certifying is near-free. Producing the record is the same pass that reached the verdict, so it lands
within ±3% of checking without it at every job count — the verdict was already computing everything
the record holds. Every certificate written over both corpora was accepted on read-back from disk:
165 of 165 clean files, 16 of 16 seeded errors.

## What it still cannot do

- **No union types.** `int` joined with `str` reaches $\top$ and gets boxed, where the honest answer
  is `int | str`. This is the single biggest source of avoidable boxing, and boxing is what costs
  proofs.
- **Import inlining can run away.** Eight files of the 68,542 timed out past 90 seconds; one file in
  `bokeh` spends 148.9 s nesting imports before exhausting the stack. Capping the nesting depth fixes
  the symptom and costs precision elsewhere — `sympy` goes from 5 diagnostics to 107 — because less
  inlined context means weaker inference. There is no separating threshold, so the right fix is to
  phase-separate loading from rewriting rather than to trade precision for the timeouts.
- **Certificates stop at checking.** Inference results carry no evidence, per the limits above.

---

Part 3 is about the two places where "do not trust what you cannot check" bites hardest: numbers
that are only approximately true, and specifications that sound like they say something.
[**Exact floats, and specifications that fight back**](/blogs/exact-floats-and-specs-that-fight-back/)
— `0.1 + 0.2 = 0.3` is a theorem in one twin and false in the other, and both are correct.

*PastaLean is open source at [github.com/siddhartha-gadgil/PastaLean](https://github.com/siddhartha-gadgil/PastaLean).*
*Paper: [PastaLean](https://openreview.net/forum?id=7vrdqmHlL1).*
