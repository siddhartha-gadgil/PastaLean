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
set_option linter.deprecated.syntax false

#doc (Manual) "PastaLean" =>
%%%
tag := "home"
%%%

```html
<section class="hero">
  <img class="logo" src="REL/assets/logo.png" alt="The PastaLean logo"/>
  <p class="tagline">Pasta for all — Python — in Lean 4</p>
  <h1>Prove your Python, don't just test it.</h1>
  <p class="lede">PastaLean transpiles Python into Lean 4 deterministically for verification.</p>

  <p class="award"><b>Best Poster Award (1st)</b> at the <a
  href="https://fmindia.cmi.ac.in/rhpl2026/">RHPL workshop</a>, <a
  href="https://www.fsttcs.org.in/2026/">FSTTCS 2026</a>.</p>

  <p class="links">
    <a class="primary" href="REL/installation/">Install</a>
    <a href="REL/getting-started/">Get started</a>
    <a href="#the-paper">Paper</a>
    <a href="https://anirudhg07.github.io/blogs/pastalean-proving-python-correct/">Blog</a>
    <a href="REL/api/">API reference</a>
    <a href="https://github.com/siddhartha-gadgil/PastaLean">GitHub</a>
  </p>
</section>
```

# How it works

```figure
pipeline.svg | The PastaLean pipeline: Python source to AST and JSON IR, through TypeInfer and codegen, to Lean 4 provable and runnable twins, and a proof when contracts are present
caption: Python source → JSON IR → TypeInfer → codegen → Lean 4, as two twins: one you prove about, one you run.
```

Given a Python program, we convert it into it's Abstract Syntax Tree(AST) and then into a JSON Intermediate Representation(IR). The IR is then passed through TypeInfer, which infers types for every binder in the program. The IR is then passed to generated the Lean 4 code.

Every function becomes *two* Lean definitions. The provable twin is pure and total, shaped for reasoning. The runnable twin, written `f'rn`, executes and must agree with CPython. Separating them lets a proof be about clean mathematics while the program still behaves like Python.

# Motivation and Intuition

Today, AI agents write most of your code. Especially Python which is the lingua franca of deep learning, data science, and a lot of tech stacks. To prove that the code is correct, we need to reason about its correctness.

Traditionally, we have relied on testing to verify correctness. However, testing is not enough, as you would know since testing only shows absence of bugs for the cases you test, and not for all possible cases. This is where formal verification comes in. Formal verification is a mathematical proof that your code is correct for all possible inputs satisfying a certain property.

Think about this way, you have your inputs following a certain property, called the precondition. You have your outputs following a certain property, called the postcondition. When you pass your inputs to the program, you want to ensure that the outputs satisfy the postcondition. This is classically called Hoare logic styled reasoning, and the precondition, program, and postcondition are together called a Hoare triple.

Assuming that your program is correct, you can prove that for all inputs satisfying the precondition, the outputs satisfy the postcondition. This is what PastaLean helps you do. Deterministic transpilation from Python to Lean 4, reason  about the Lean 4 code using Hoare logic and finally prove that your Python code is correct checked by Lean 4.

# Why not just use LLMs?

TL;DR You want to let a verified trustable and deterministic tool to convert from Python to Lean 4, and then use LLMs to fill in the proofs, which are checked by Lean. You do not let any non-determinism kick in your pipeline which you cannot trace/do anything about easily. Trust the transpiler and the Lean4 checker.

- *Determinism.* The same Python file gives the same Lean file on every run. A translation
  you can reproduce is one you can audit, review once, and keep reviewed.
- *A traceable failure.* Each construct is emitted by a named generator in `PyGens`, so a bad
  translation is a defect in a specific pass. Fixing it there fixes every program that hits
  the same construct. A model's mistranslation is a single sample, and the next run may hide
  it rather than fix it.
- *Measured accuracy.* The paper runs the same benchmarks through Claude Opus 4.8. Its
  translations score below transpilation, and some of them do not faithfully model the Python
  they came from.
- *Cost and speed.* Sampling a model until it produces Lean that elaborates costs time and
  money on work the transpiler does once, in a single pass.
- *What the model is for.* Proof search is the step where a wrong answer is caught
  automatically: Lean rejects a bad proof before you trust it. Note that nothing checks a bad
  translation for you, which is why that half of the pipeline is a transpiler.


# From a Python contract to a Lean proof

`argmax` picks the predicted class out of a vector of scores. The `Ensures` line states the
specification: the score at the returned index is at least every score in the list. You write
that line yourself. Note that no trivial function satisfies it, so proving it says something
real about the program.

```python
def argmax(scores: list[int]) -> int:
    Requires(len(scores) > 0)
    best = 0
    for i in range(len(scores)):
        Invariant(all(scores[best] >= scores[j] for j in range(i)))
        if scores[i] > scores[best]:
            best = i
    Ensures(all(scores[Result()] >= s for s in scores))
    return best
```

The loop becomes a Lean loop. The index is no longer a guess: {name}`pyListGetProof` carries a
proof that `i` is in range, so `scores[i]` has no out-of-bounds case to fall back on.

```lean
def argmax := fun (scores : List Int) ↦
  (do
    let mut best : Int := (0 : Int)
    for hb'i : i in (PastaLean.pyRange (PastaLean.pyLen scores)) do
      let _ :=
        Libraries.passta.pyPassInvariant
          (PastaLean.pyAll ((PastaLean.pyRange i).map fun (j : Int) => decide (scores⦋best⦌ ≥ scores⦋j⦌)))
      if h_1 : PastaLean.pyListGetProof scores i (PastaLean.pyRange_len_bound_of_eq rfl hb'i) > scores⦋best⦌ then
        best := i
    return best : Id _)
```

The contract becomes a Hoare triple and `Invariant` becomes the loop invariant that `mvcgen`
needs. PastaLean produces the statement and the four open goals. You write the script that
closes them. Note that PastaLean proves nothing here, and that the statement cannot be weakened
to make a proof go through.

```lean
@[spec]
theorem argmax_spec :
    ⦃⌜PastaLean.pyLen scores > (0 : Int)⌝⦄ argmax scores ⦃⇓best => ⌜∀ s ∈ PastaLean.pyIter scores, scores⦋best⦌ ≥ s⌝⦄ :=
  by
  mvcgen [argmax, PastaLean.pyRange_forIn, PastaLean.pyRange_forIn_start] invariants
  · ⇓⟨cur, best⟩ =>
    ⌜let i := (cur.prefix.length : Int);
      ∀ j ∈ PastaLean.pyIter (PastaLean.pyRange i), scores⦋best⦌ ≥ scores⦋j⦌⌝
  case vc3.pre => simp
  case vc1.step.isTrue hpre pref cur suff hsplit b hgt hinv =>
    have hcur := range_split_cur hsplit
    intro j hj
    grind [pyListGetProof_eq_getItem]
  case vc2.step.isFalse hpre pref cur suff hsplit b hle hinv =>
    have hcur := range_split_cur hsplit
    intro j hj
    grind [pyListGetProof_eq_getItem]
  case vc4.post.success hpre r hinv =>
    intro s hs
    simp only [pyIter, PyIterable.toPyList, id_eq] at hs
    simp only [pyIter, PyIterable.toPyList, id_eq, pyRange_mem, pyRange_length,
      pyLen_list, Int.toNat_natCast] at hinv
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hs
    have hlt : (idx : Int) < (scores.length : Int) := by exact_mod_cast hidx
    grind only [pyLen_list, getItem_toNat]
```

Lean elaborates every block above when this site is built, so the proof on this page is checked
on every build. `#print axioms` reports `propext`, `Classical.choice` and `Quot.sound`. Note
that there is no `sorry` and no appeal to `native_decide`. Hover any identifier to see the type
Lean gave it.

PastaLean also emits a second definition, `argmax'rn`, which is the one that executes. The
*Twins and trust* page explains why the provable and runnable halves are kept apart.

# Where it stands

```html
<table>
<tr><th>Dataset</th><th class="num">Elaborated</th><th class="num">Tests passed</th></tr>
<tr><td>HumanEval⁺</td><td class="num"><strong>151/164</strong> (92.1%)</td><td class="num"><strong>7,007/7,007</strong> (100%)</td></tr>
<tr><td>LeetCode</td><td class="num"><strong>2,391/2,589</strong> (92.4%)</td><td class="num"><strong>208,736/215,126</strong> (97.0%)</td></tr>
<tr><td>LiveCodeBench</td><td class="num"><strong>469/476</strong> (98.5%)</td><td class="num"><strong>10,213/10,213</strong> (100%)</td></tr>
</table>
```

*Elaborated* means the generated Lean type-checks. *Tests passed* means the runnable twin gives
CPython's answer on every one of that problem's test cases.

# The paper

```html
<p class="paper-title">PastaLean: Deterministic transpilation from Python to Lean for
Verification</p>
<p class="paper-authors"><strong>Anirudh Gupta</strong><sup>1</sup>
&#183; Petros Markopoulos<sup>2</sup>
&#183; Siddhartha Gadgil<sup>1</sup></p>
<p class="paper-affils"><sup>1</sup>Indian Institute of Science, Bengaluru
&#160;&#160; <sup>2</sup>University of California San Diego</p>
<p class="links"><a class="primary" href="https://arxiv.org/abs/2610.34205">Read it on arXiv</a></p>
```

# Citation

If PastaLean is useful in your own work, please cite the paper. Questions about using it are
welcome on the [contact page](REL/contact/).

```text
@misc{gupta2026pastalean,
  title  = {PastaLean: Deterministic transpilation from Python to Lean for Verification},
  author = {Anirudh Gupta and Petros Markopoulos and Siddhartha Gadgil},
  year   = {2026},
  eprint = {2610.34205},
  archivePrefix = {arXiv},
  url    = {https://arxiv.org/abs/2610.34205}
}
```

# Typing Python

Translation depends on knowing the type of every binder, so PastaLean carries its own Python
type engine, written in Lean 4 and free of any Mathlib dependency. The figures below measure it
against the standard baselines.

```figure
typeevalpy.svg | TypeEvalPy autogen: TypeInfer 72.7% exact match vs HeaderGen 65.7%, Jedi 37.0%, Scalpel 20.2%, Type4Py 7.0%
typybench.svg | TypyBench: TypeInfer TypeSim 0.284 vs pyrefly 0.243, pyre 0.239, pytype 0.158, hityper 0.105
caption: Inference accuracy against the standard baselines. TypeEvalPy autogen, exact match; TypyBench, TypeSim.
```

```figure
timings.svg | Type inference time over 50 real projects, log scale: TypeInfer 135 s, pyrefly 228 s, pyre 259 s, pytype 2,015 s, hityper 11,652 s
caption: Wall-clock inference time over 50 real projects. TypeInfer is the fastest of the five, and the most accurate.
```

# Start here

```html
<div class="cards">
  <div class="card"><h4><a href="REL/installation/">Installation</a></h4>
    <p>Lean, uv, Mathlib's cache, and the memory floor.</p></div>
  <div class="card"><h4><a href="REL/typeinfer/">TypeInfer</a></h4>
    <p>The Python type engine, standalone and Mathlib-free.</p></div>
  <div class="card"><h4><a href="REL/proving/">Proving Python</a></h4>
    <p>Contracts, specifications, and what a proof buys you.</p></div>
  <div class="card"><h4><a href="REL/refute/">Refute</a></h4>
    <p>Look for a counterexample before you look for a proof.</p></div>
  <div class="card"><h4><a href="REL/api/">API reference</a></h4>
    <p>4,511 declarations across PastaLean, Libraries and TypeInfer.</p></div>
  <div class="card"><h4><a href="REL/contributing/">Contributing</a></h4>
    <p>One bug per issue; discuss before a large branch.</p></div>
</div>
```
