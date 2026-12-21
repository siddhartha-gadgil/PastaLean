---
title: "Exact Floats, and Specifications That Fight Back"
description: "0.1 + 0.2 = 0.3 is a theorem in PastaLean's provable twin and false in its runnable one, and both are right. Plus: how to tell a specification that says something from one that only sounds like it."
date: 2026-10-29
seoTitle: "Exact rationals vs IEEE floats in Lean, and mutation-testing your specifications | Anirudh Gupta"
seoDescription: "0.1 + 0.2 = 0.3 is a theorem in PastaLean's provable twin and false in its runnable one, and both are right. Plus: how to tell a specification that says something from one that only sounds like it."
datePublished: 2026-10-29
series:
  name: "Building PastaLean"
  part: 3
  total: 3
crossPost: false
---

[Part 1](/blogs/pastalean-proving-python-correct/) built a deterministic translator from Python to
Lean 4, because a translation you cannot reproduce is not evidence.
[Part 2](/blogs/typeinfer-the-types-python-never-wrote/) recovered the types Python never wrote, and
made the type checker ship a certificate, because a verdict you cannot re-check is not evidence
either.

Both were the same move: refuse to accept something that merely looks true. This post is about the
two places that move costs the most.

The first is arithmetic. Floating point is the part of every program that is *approximately* right,
and approximately right is exactly what a proof cannot be built on. The second is the specification
itself — the one artifact in the whole pipeline that nothing downstream can check for you, because
it is the definition of what "correct" means. A wrong specification does not fail. It gets proved.

## Floating point has no ring, so `ring` has nothing to say

A double-precision float is a binary fraction, so it can only represent numbers of the form $m/2^{k}$. The decimal $0.1$ is not
one of them, any more than $1/3$ has a finite decimal expansion. What you get when you write `0.1`
is the nearest double:

$$\mathrm{fl}(0.1) \;=\; \frac{3602879701896397}{2^{55}} \;=\; 0.1000000000000000055511151231257827\ldots$$

So the sum of the two nearest doubles to $0.1$ and $0.2$, rounded, and the nearest double to $0.3$,
are different numbers. Written out exactly:

$$
\begin{aligned}
\mathrm{fl}(0.1) \oplus \mathrm{fl}(0.2) &= 0.3000000000000000444089209850062616\ldots \\
\mathrm{fl}(0.3) &= 0.2999999999999999888977697537484345\ldots
\end{aligned}
$$

That is the familiar part. The part that matters for verification is much
worse than an inequality: **IEEE addition is not associative.**

```python
(0.1 + 0.2) + 0.3      # 0.6000000000000001
0.1 + (0.2 + 0.3)      # 0.6
```

Associativity is the axiom underneath every tactic that rearranges arithmetic.
`ring` works by normalising both sides of an equation into a canonical form, and you cannot
normalise in a structure where regrouping changes the value. Over IEEE doubles there is no
commutative ring, no field, no ordered field — so `ring` does not apply, `linarith` does not apply,
and Mathlib's body of results about `ℚ` and `ℝ` is about something else.

You can still reason about floats. It is a different discipline — error bounds, interval
arithmetic, explicit rounding models — and it is a research programme of its own rather than a thing
you get for free by translating a Python function.

## So the provable twin does not use floats

Recall from part 1 that PastaLean emits every function twice: a **provable** twin and a
**runnable** one. This is the sharpest place where they part company.

In the provable twin a Python `float` becomes an exact rational, `ℚ`. A literal is read at its
decimal face value — `0.1` becomes exactly $1/10$, the number the programmer wrote down, not the
double the hardware would have picked. In the runnable twin the same literal stays an IEEE `Float`.

In the provable twin:

```lean
example : (0.1 : Rat) + (0.2 : Rat) = (0.3 : Rat) := by norm_num   -- a theorem
#eval ((0.1 : Rat) + (0.2 : Rat))                                  -- 3/10
```

In the runnable twin:

```lean
#eval ((0.1 : Float) + (0.2 : Float) == (0.3 : Float))             -- false
```

Both of those are correct, because they are claims about two different objects. The first is about
the rational number one tenth. The second is about a particular 64-bit pattern. Python's `0.1`
denotes the second, and means the first.

### The proof is about `ℚ` and `List`; the code that runs uses `Float` and `Array`

A theorem about the provable twin is **not literally a theorem about the code that runs.** They are
two Lean definitions. The proof is stated over `ℚ` (or `ℝ`, inside a function that needs
transcendentals) and over `List`; the twin that executes uses `Float` and `Array`.

PastaLean does **not** prove that the runnable twin refines the provable one. The two are tied
empirically instead, by running the runnable twin against CPython on every test case the benchmark
datasets carry — 232,346 of them — and checking the answers agree. Making that tie a proof is
future work.

For a program whose
logic is integer, string, list or dictionary work — which is most of the logic worth verifying — the
two twins compute over the same mathematical objects and the gap is narrow. For a program whose
answer genuinely depends on rounding behaviour, the provable twin is a model of what the programmer
meant, and the proof is a proof about that model.

### `float('inf')`, where exactness stops being enough

Switching to `ℚ` buys exact arithmetic and immediately creates a new problem, because `ℚ` is a field
and fields have no infinities. And Python programmers use infinity constantly, in one idiom:

```python
best = float('inf')
for x in xs:
    best = min(best, x)
```

There is no rational number for that literal to denote. The exact-mode runtime therefore represents
it as a large finite sentinel, $M = 10^{30}$. That *executes* the idiom correctly for any realistic
input — though a function that *returns* infinity, such as the minimum of an empty list, still
disagrees with CPython, because $10^{30}$ prints as $10^{30}$. And it proves nothing at all.

The reason is one line of arithmetic. The property the idiom depends on is that infinity is an upper
bound of everything:

$$\forall x,\; x \le \mathit{inf}$$

For a finite $M$ this is simply false, and the counterexample is immediate: take $x = M + 1$. So the
postcondition you actually want — *the result is a lower bound of the list* — is not provable,
because the initial value is not an upper bound of anything in particular.

The fix is to use a type that genuinely has the endpoints. Adjoining a greatest and least element to
the rationals gives the extended rationals:

$$\overline{\mathbb{Q}} \;=\; \mathbb{Q} \cup \{-\infty, +\infty\}$$

which in Lean is `WithBot (WithTop ℚ)`. The choice of construction is doing real work here. It is
built from `Option`, so it stays **computable**: Lean will actually evaluate it, which means one
type both executes and proves. The obvious alternative, Mathlib's `EReal`, is built on `ℝ` and is
`noncomputable` — Lean can reason about it but cannot run it — so it would buy the proof and lose
the program.

With that, the order laws the idiom depends on stop being assumptions and become theorems inherited
from Mathlib:

```lean
abbrev XRat := WithBot (WithTop ℚ)       -- Option-based, hence computable
def INF    : XRat := ⊤
def NEGINF : XRat := ⊥

@[simp] theorem le_INF  (x : XRat) : x ≤ INF := le_top
@[simp] theorem min_INF (x : XRat) : min x INF = x := by simp

-- what the generated `best = inf; for x in xs: best = min(best, x)` needs:
theorem minReduce_le (xs : List XRat) : ∀ x ∈ xs, minReduce xs ≤ x
```

That last one is exactly the postcondition the finite sentinel made unprovable, and it is now a
one-line consequence of `le_INF` and `min_INF`.

`XRat` is available today as a primitive a contract can name directly. Automatic
lowering is **not** wired into the code generator yet — that needs a `PyType` variant for
TypeInfer to assign to infinity-bearing variables, plus coercions on the finite values, plus the
Python-operator instances for `XRat`. Until then, plain execution keeps the computable sentinel.

And one case gets no representation at all. `float('nan')` has no honest rational value: a real NaN
propagates through arithmetic and compares `False` against everything including itself, and `0`
does neither. Rather than pick a value that is silently wrong, exact mode **panics** and tells you
to use `--approx` for genuine NaN semantics. Refusing to answer is the only correct behaviour when
every available value is wrong.

## A specification can be exactly true and say nothing

Everything above is about not trusting arithmetic that is approximately true. The rest of this post
is about not trusting a specification that is *exactly* true and says nothing.

Here is a real specification from the benchmark suite. The function counts vowels in a word, with
`y` counting only at the end:

```python
def vowels_count(s):
    Ensures(0 <= Result())
    Ensures(Result() <= len(s))

    if s == "": return 0
    Assert(len(s) >= 1)
    cnt = len(list(filter(lambda ch: ch in "aeiouAEIOU", s)))
    Assert(0 <= cnt <= len(s))
    if s[-1] in "yY":
        Assert(cnt <= len(s) - 1)
        cnt += 1
    Assert(0 <= cnt <= len(s))
    return cnt
```

Every clause in that file is a *bound*. The answer is at least zero and no more than the length of
the string; the running count stays within the same window. All of it is true. All of it is equally
true of every possible vowel-counting function, and of a great many functions that count nothing at
all. Not one clause mentions a vowel.

Now break the implementation on purpose — flip one comparison in the loop — and run it on `"candy"`.
It returns `0`. The correct answer is `2`. And the specification is perfectly happy, because
$0 \le 0 \le 5$.

Every other gate in the pipeline is blind to this. The spec is
syntactically fine. It parses, it has no unbound names, it mentions `Result()`, it holds on every
recorded test input, and the contracted file behaves identically to the reference. A proof assistant
will cheerfully prove it. It is also worthless.

### Ask which wrong programs the specification rejects

So PastaLean asks the question backwards. Instead of *is this specification true?*, which is cheap
and insufficient, it asks: **which broken implementations does this specification catch?**

This is classical mutation testing with the roles inverted. Normally you mutate the program to score
the *test suite*. Here the mutants play the part of the test suite and the **contract** is the
artifact being scored. It is the question a Dafny or Verus user asks by hand — "would a broken
implementation still verify?" — asked automatically and for every mutation in a table.

Single-point mutations of the implementation — never of a contract, which would be mutating the
specification rather than testing it:

| family | mutations |
|---|---|
| comparisons | `<`↔`<=`, `==`↔`!=`, `<`↔`>`, `in`↔`not in` |
| arithmetic | `+`↔`-`, `*`→`+`, `//`→`*`, `%`→`//`, `**`→`*`, operand swap |
| logic | `and`↔`or`, drop a `not`, force an `if` to `True`/`False` |
| constants | integer ±1, boolean flip, each `range` argument ±1, slice bound +1 |
| intent | `min`↔`max`, `all`↔`any`, reverse or drop a `sort` |
| the blunt one | `return_const` — always return the answer to the first recorded input |

Each mutant gets one of four verdicts:

| verdict | meaning |
|---|---|
| **killed** | some contract fired, or some `Ensures` came out false |
| **survived** | it returned a **wrong answer** that every contract accepted |
| **crashed** | it only raised or hung, so the specification never got a say |
| **equivalent** | no recorded input tells it apart from the reference |

$$\text{score} \;=\; \frac{\text{killed}}{\text{killed} + \text{survived}}$$

Crashed and equivalent mutants are excluded from both halves of that fraction, and the asymmetry is
deliberate in both directions: a specification gets no credit for a mutant it was never given a
chance to reject, and no penalty for a mutant that is not actually wrong.

`return_const` deserves its own note. A function that ignores its input and returns one memorised
answer is as wrong as a function can be while still having the right type, which makes it the
bluntest available probe for a specification that only *bounds* its output — like the vowel
counter's. Such a spec lets it straight through.

### What this measures on 164 real specifications

Run over the HumanEval benchmark track: 164 units, every one carrying contracts, 2,633 mutants
generated, and every unit scored.

<svg viewBox="0 0 660 176" role="img" aria-labelledby="mut-t mut-d" style="width:100%;height:auto;font-family:ui-sans-serif,system-ui,sans-serif">
  <title id="mut-t">How 2,633 mutants were classified</title>
  <desc id="mut-d">Of 2,633 generated mutants, 171 crashed and 196 were equivalent to the reference and are excluded from scoring, leaving 2,266 effective mutants. Of those, 1,935 were killed by some contract and 331 survived with a wrong answer the specification accepted, a pooled kill rate of 85.4 percent.</desc>
  <text x="0" y="13" font-size="11.5" font-weight="600" fill="var(--ink,#1c1917)">All 2,633 generated mutants</text>
  <g stroke="var(--line,#64748b)" stroke-width="0.8">
    <rect x="0" y="22" width="462.3" height="28" fill="#d6d3d1"/>
    <rect x="462.3" y="22" width="34.9" height="28" fill="#f5f5f4"/>
    <rect x="497.2" y="22" width="40.0" height="28" fill="#f5f5f4"/>
  </g>
  <g font-size="10.5" fill="var(--ink,#1c1917)" text-anchor="middle">
    <text x="231" y="40">effective &#183; 2,266</text>
  </g>
  <g font-size="9.5" fill="var(--muted,#78716c)">
    <text x="537" y="64" text-anchor="end">never scored: 171 crashed + 196 equivalent</text>
  </g>
  <text x="0" y="110" font-size="11.5" font-weight="600" fill="var(--ink,#1c1917)">The 2,266 the specifications were actually asked about</text>
  <g stroke="var(--line,#64748b)" stroke-width="0.8">
    <rect x="0" y="119" width="394.8" height="28" fill="#a16207"/>
    <rect x="394.8" y="119" width="67.5" height="28" fill="#fde68a"/>
  </g>
  <g font-size="10.5" text-anchor="middle">
    <text x="197" y="137" fill="#fff" font-weight="600">killed &#183; 1,935</text>
    <text x="428" y="137" fill="var(--ink,#1c1917)">331</text>
  </g>
  <g font-size="9.5" fill="var(--muted,#78716c)">
    <text x="0" y="166">pooled kill rate 85.4%</text>
    <text x="428" y="160" text-anchor="middle">survived</text>
    <text x="462" y="172" text-anchor="middle" fill="#92400e">a wrong answer the spec accepted</text>
  </g>
</svg>

The pooled kill rate is **1,935 of 2,266 effective mutants, 85.4%**; the mean per-unit score is
**0.85**. More informative than either average is the shape of the distribution: **114 of the 164**
specifications kill every effective mutant thrown at them, **5 kill none at all**, and 45 sit
somewhere in between. It is a spike at the top with a thin tail — most contracts in this corpus
genuinely pin down their function, and a handful are the vowel counter.

Kills by marker:

| marker | mutants killed |
|---|---|
| `Ensures` | 1,160 |
| `Invariant` | 385 |
| `Assert` | 382 |
| a bare Python `assert` | 5 |
| `Requires` | 3 |

Postconditions do most of the work, as they should. But loop invariants and in-body assertions
together account for nearly two fifths of all kills — they are not merely proof scaffolding, they
are independently load-bearing as specification. Preconditions catch almost nothing, which also makes
sense: a precondition constrains the *input*, and these mutants all produce valid inputs and wrong
outputs.

The mutation sweep is the last rung of a ladder, and the rungs run cheapest first: does the file
parse; does every contract name something that is actually bound at that point; does it claim
anything substantive about the return value; does the contracted file still behave like the
reference on its recorded tests; and only then, which broken implementations does it reject. When
the pipeline is repairing a specification it stops at the first failed rung, since there is no point
scoring a file that does not parse. The verify-only sweep reported here runs every rung on every
unit, which is why the four failures below still carry mutation numbers.

Four of the 164 units never get past the static rungs, carrying six errors between them of exactly
two kinds: three put an `Ensures` inside a nested helper, where it is read in the wrong scope, and
three claim nothing substantive about the return value at all. Both are decidable by reading the
syntax tree, which is the organising principle of the whole ladder — **no model is asked for a
judgement that a parser or a test run can settle.** The entire sweep above cost zero language-model
calls.

### What the score does not mean

A mutation score is a lower bound on specification strength and never a proof of adequacy.

- **The inputs are the recorded ones.** A postcondition that is false on an input no recorded test
  reaches still passes. Generating inputs — property-based testing, or fuzzing the recorded shapes —
  is the obvious next step and is not implemented.
- **The mutants are single-point and syntactic.** A specification can score a perfect 1.00 and still
  miss a property that no operator in the table above perturbs.
- **None of it says anything about provability.** A true, non-vacuous, correctly scoped contract can
  still defeat every tactic available. Scoring a specification and proving it are separate problems.

And the one question the ladder cannot answer at all: *does this specification capture what the
function is FOR, or an incidental property that happens to hold?* The vowel counter's bounds are not
false, and they are not even vacuous in a technical sense — they are simply about the wrong thing. A
model can be asked that question and its answer recorded, but it is advisory and gates nothing,
because the one artifact a human genuinely has to read and agree with is the specification. That is
the irreducible residue of the whole pipeline. Everything else is checkable.

## The common thread

Three posts, one argument, applied at three layers.

A model-written translation cannot be audited, so the translator is a fixed tool. An inferred type
is a claim about the program, so the laws it rests on are machine-checked and its verdicts ship a
record you can re-verify without the engine. A float is approximately a number, so the provable twin
uses the number — and says plainly where that leaves a gap, rather than hiding it. A specification
is the definition of correct, so it is asked not whether it is true but what it rejects.

None of these is a clever trick. They are the same refusal each time: **do not accept something
because it looks true, when you could check.** And where that refusal is impossible — whether the
runnable twin really refines the provable one, whether the specification means what you wanted —
each post says so instead of letting the silence imply otherwise.

Which leaves the specification, and nothing behind it. Everything else in these three posts is a
mechanism for not having to trust something; that last one is the place where you do.

---

*Earlier in this series: [the transpiler](/blogs/pastalean-proving-python-correct/) and
[the type engine](/blogs/typeinfer-the-types-python-never-wrote/).*

*PastaLean is open source at [github.com/siddhartha-gadgil/PastaLean](https://github.com/siddhartha-gadgil/PastaLean).*
*Paper: [PastaLean](https://openreview.net/forum?id=7vrdqmHlL1).*
