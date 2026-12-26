# PastaLean

<div align="center">
<img src="./src/static/logo.png" width="200" height="200" />
<p>Pasta for All - Python - in Lean4</p>
</div>

PastaLean transpiles Python code into Lean 4 and verifies it there. As the name suggests, it is not meant for one small use-case but for all Python code (well, as much of it as possible) and its behaviours. Modelling Python in Lean 4 is hard: Python is dynamically typed and, well, Python, making life easy for everyday users and harder for us.

> PastaLean originates from "PyAstLean" (which means Python to Lean via AST). Who doesn't love Pasta. It's Pasta for all, which if you didn't yet guess, comes from the Lean's "for all" logo.

**Blog:** [PastaLean: proving Python correct](https://anirudhg07.github.io/blogs/pastalean-proving-python-correct/) · **Paper:** [arXiv](https://arxiv.org/abs/2610.34205) ·

PastaLean was awarded the **Best Poster Award(1st position)** at the [RHPL workshop](https://fmindia.cmi.ac.in/rhpl2026/) at [FSTTCS](https://www.fsttcs.org.in/2026/) Conference 2026.

> [!NOTE]
> PastaLean is under heavy development, and bugs are being fixed to improve the quality of our conversion.
> Contributions are very welcome: see [CONTRIBUTING.md](CONTRIBUTING.md). Please open an issue for discussing before making a PR. Thanks!

## Table of Contents

- [Features](#features)
- [Results](#results)
- [How it works?](#how-it-works)
- [Type Inference (TypeInfer)](#type-inference-typeinfer)
- [Verifying with contracts](#verifying-with-contracts-and-how-postcondition-proving-can-fail)
- [Libraries](#libraries)
  - [How to add your own library](#how-to-add-your-own-library)
- [Install](#install)
- [Using PastaLean everyday](#using-pastalean-everyday)
  - [Command line](#command-line)
  - [Type checking](#type-checking)
  - [HTTP API](#http-api)
  - [Python API](#python-api)
  - [MCP server and skill](#mcp-server-and-skill-llm-driven-verification)
- [Testing](#testing)
- [Reproducing the paper results](#reproducing-the-paper-results)
- [Contributing](#contributing)

## Features

- Transpiles Python code to Lean 4 code.
- The tool gives 2 functions for the same piece of code, one `provable` and one `computable`(marked with `'rn`).
- These functions have subtle differences in their implementation, for their respective purposes as you can guess.
- Verification of the code(using assert and contract statements) using tactics like `taste?`, `mvcgen`, etc.
- A standalone type inference engine and type checker for Python, [TypeInfer](#type-inference-typeinfer), that runs without Mathlib.

## Results

<table align="center">
<tr>
<td valign="top">

| Dataset       | Elaborated              | Tests passed                |
| ------------- | ----------------------- | --------------------------- |
| HumanEval⁺    | **151/164 (92.1%)**     | **7,007/7,007 (100%)**      |
| LeetCode      | **2,391/2,589 (92.4%)** | **208,736/215,126 (97.0%)** |
| LiveCodeBench | **469/476 (98.5%)**     | **10,213/10,213 (100%)**    |

</td>
<td valign="top">

|                                     | HumanEval⁺ | LiveCodeBench |
| ----------------------------------- | ---------- | ------------- |
| LLM writes Lean, pass@1             | 75.4%      | 52.5%         |
| LLM writes Lean, pass⁵ (all 5 work) | 62.8%      | 31.4%         |
| **PastaLean, Lean compiles**        | **92.1%**  | **98.5%**     |

</td>
</tr>
</table>

<p align="center">
  <img src="./docs/resources/images/typeevalpy.svg" alt="TypeEvalPy autogen: TypeInfer 72.7% exact match vs HeaderGen 65.7%, Jedi 37.0%, Scalpel 20.2%, Type4Py 7.0%" width="29%"/>
  <img src="./docs/resources/images/typybench.svg" alt="TypyBench: TypeInfer TypeSim 0.284 vs pyrefly 0.243, pyre 0.239, pytype 0.158, hityper 0.105" width="29%"/>
  <img src="./docs/resources/images/typecheck.svg" alt="Type checking, 195 seeded errors: caught / errors on originals / time — TypeInfer 95.9%/0.0%/0.56 s, pyright 95.4%/5.5%/2.23 s, zuban 95.4%/11.0%/0.13 s, pyrefly 94.9%/6.8%/0.28 s, ty 94.9%/4.1%/0.07 s, mypy 92.8%/19.2%/0.96 s" width="38%"/>
</p>

_Elaborated_ means the generated Lean type-checks. _Tests passed_ means the runnable twin gives
CPython's answer on every one of that problem's test cases. The type checker's precision on
mypy_primer and the per-category numbers are under [Type checking](#type-checking) and in
[TypeInfer](#type-inference-typeinfer).

## How it works?

Let's give a brief overview of how PastaLean works here.

<p align="center"><img src="./docs/resources/images/pipeline.svg" alt="The PastaLean pipeline: Python source → AST/JSON IR → TypeInfer + codegen → Lean 4 (provable and runnable twins) → proof, if contracts" width="80%"/></p>

1. **Parse.** Python's own `ast` module parses the source, and [`node_visitor.py`](./src/transpile/node_visitor.py) turns the tree into a JSON IR, one object per node. A few Python-side passes tag it (IO/exception effects, library imports, top-level state).
2. **Annotate.** [`TypeInfer`](./TypeInfer/) infers a type for every binder it can and stamps it on the IR — it rewrites nothing else.
3. **Generate.** One persistent Lean backend (`py2lean`, booting Mathlib once) receives the IR a statement at a time; each node type has one `@[pygen "Node"]` generator in [`PastaLean/PyGens/`](./PastaLean/PyGens/) that emits typed Lean syntax calling the runtime in [`PastaLean/PyAPI/`](./PastaLean/PyAPI/).
4. **Elaborate.** The result is checked by Lean's elaborator — the oracle for whether a translation makes sense — and, if the Python carries contracts, the emitted spec theorems are proved with `taste?`/`mvcgen`.

The design rationale for each of these choices is in [`docs/resources/design-choices.md`](./docs/resources/design-choices.md).

### Some Unique Python Features and How we handle them

Python has some unique features that make it hard to model in Lean because of the differences in the type systems. Not just that, but also it's own special features which we are forced to model in Lean. Let's take a look at some of them:

<details><summary>Dynamic Typing</summary>

Python supports dynamic typing, while Lean is a statically typed language. The key to solving a lot of problems in modelling Python in Lean is to have a type system that can handle dynamic typing.
Among all the problems, this has been the toughest one. The answer we found was something called [Gradual Typing](https://jsiek.github.io/home/WhatIsGradualTyping.html). The idea is to have a special total fallback type — we call it `PyAny` in the code which any Python value can box into.

We constructed a [TypeInfer](./TypeInfer/) engine which can infer the types of the variables in the Python code, made a Lattice following the rules of gradual typing and fine-tuning it for Python's type system. It infers a _concrete_ Lean type (`Int`, `List String`, ...) wherever it can, and only falls back to `PyAny` for the slots it genuinely can't pin — so `PyAny` is rare, not everywhere.

For example: `int` and `bool` in Python can be used interchangeably in some cases (like `1 == True`), so we have to make sure that the type inference engine can handle this. `PyAny` has given us a lot of flexibility in modelling Python's dynamic typing in Lean.

</details>

<details><summary>Multiple Return Types</summary>

This is another tough one. Python allows for a function to return different types based on the input arguments. When the branches disagree, we box the result to `PyAny`; when they all agree, we return the specific type, as one would expect (and it stays provable).

```python
def classify(n):
    if n > 0:
        return "positive"   # str
    return 0                # int   ->  the whole function returns PyAny
```

_Why don't we make something like `Int | String` Union type?_
Well, we can do that, but then Python doesn't even follow that. A function saying it will return `int` in the signature can return a `str` in some cases. Dealing with that is a nightmare, rather simply returning `PyAny` is a better idea. It might not be precise, but it is sound, and it works.

</details>

<details><summary>Mutations, not just Values but also Types</summary>

We use simply `do` notation (with `let mut`) to model mutations in Lean. As long as the Type doesn't change, no fancy tricks needed.
But Python lets a variable _change type_ mid-function, so `TypeInfer` tracks each variable's type and, the moment two incompatible types meet in one slot, marks it `PyAny`.

Now `PyAny` is a _tagged union_ (`.int`, `.str`, `.list`, ...), and its operators are single delegating functions that **dispatch on the runtime tag**:

```python
x = 5        # x : PyAny (holds .int 5)
x = x + 1        # boxes 1 to PyAny, then +ₚ inspects both tags:
             #   both .int  ->  unwrap, do the Int addition, re-box as PyAny
```

So `x + 1` is _one_ operator (`PyAny.add`) looking at the tags — `.int + .int` does integer addition, `.str + .str` concatenates, `1 + "a"` softly yields `.none` — and re-boxing. The `Int` addition happens _inside_ on the unwrapped tag, not on a statically-typed `Int` we cast to and from. Container ops (`x[i]`, `len(x)`, `for e in x`) work the same way: they **delegate** to the boxed value's own `List`/`String` instance rather than reimplement anything.

</details>

<details><summary>What about Polymorphic Function?</summary>

> Polymorphic functions are functions that can operate on different types of data or objects, allowing the same function to perform similar operations on various types of inputs.

Yes, for example(this is for Parametric Polymorphism):

```python
def add(x, y):
    return x + y

add(1, 2)              # 3
add("Hello", "World")  # HelloWorld
```

If no types are given (or can't be inferred), we box the params to `PyAny` so _one_ definition works at every type. `add(1,2)` and `add("Hi","!")` both run off the same `def add (x : PyAny) (y : PyAny) := x +ₚ y` — the `+ₚ` (`PyAny.add`) dispatches on the runtime tags, exactly as above. Again: tag dispatch, not a cast round-trip.

</details>

<details><summary>Value Semantics — Python mutates in place, Lean doesn't</summary>

Python containers are mutable objects; Lean values are immutable. So an in-place mutation becomes a **rebuild-and-reassign**:

```python
xs.append(3)          #  ->  xs := pyAppend xs 3
d[k] = v              #  ->  d  := pySetItem d k v
```

The runtime helper returns a _new_ container, and codegen stores it back into the `let mut` variable. Library functions that mutate their argument (`heapq.heappush(h, x)`) declare this in `Libraries/`, and the core lowers them the same way (`h := pyHeappush h x`) — no library names live in the codegen.

</details>

<details><summary>Function Scoping vs Block Scoping</summary>

Python is **function-scoped**: a name assigned _anywhere_ in a function body — inside `if`/`elif`/`else`, `for`, `while`, `try`/`except`/`finally`, `with`, and **any depth of nested loop** — lives in the one enclosing function scope and stays visible after the block. Lean is **block-scoped**: a `let`/`let mut` inside a branch or loop body dies with that block. So a variable first bound inside a block and read outside it is **hoisted**: codegen pre-declares one enclosing `let mut x : T := default` before the block, and each branch/body assignment becomes a reassignment of that single variable.

```python
for i in range(n):
    for j in range(n):
        y = i * j     # first bound in the innermost loop...
return y               # ...still visible here (hoisted to `let mut y : Int := default` before the OUTER loop)
```

The type `T` comes from `TypeInfer`; a variable bound at _different_ types across branches becomes `PyAny` (initialised to `emptyPyAny`, i.e. `None`), so the branches box into one slot. The only constructs that get **their own** scope — matching Python 3 — are `def`, `lambda`, and comprehensions/generators; everything else shares the function scope.

</details>

<details><summary>None and Optional</summary>

Python's `None` and `Optional[T]` map to Lean's `Option`. Tree/linked-list fields default to `None`, so `TreeNode.left : Option TreeNode`; a field access then unwraps:

```python
root.val              #  root : Option TreeNode  ->  (root.getD default).val
```

</details>

<details><summary>Same Syntax, Different Semantics for Different Types(Ad-hoc Polymorphism)</summary>

We use TypeClasses and instances on different types, to model this. Best example is the `len` function.

```python
len([1, 2, 3]) # returns 3
len("Hello") # returns 5
len({"key": "value"}) # returns 1
```

We create a TypeClass called `PyLen` under which instances for Types like `List`, `String`, `Dict` are created. Each instance has its own implementation of the `len` function. See [PyLen](./PastaLean/PyAPI/CommonProtocols/Length.lean) for more details.

Similarly other functions behaving differently for different types but have the same syntax, are modelled using TypeClasses and instances.

</details>

<details><summary>Default Arguments</summary>

Yes, we support it.

```lean
def add (a : Int) (b : Int := (10 : Int)) :=
  a +ₚ b
```

If an argument's type is not given, `TypeInfer` infers it from the default value and from how the argument is used. If it cannot, the argument (and possibly the return type) falls back to `PyAny`, so annotate it when you want a provable function.

</details>

<details><summary>Two twins — one to prove, one to run</summary>

Every function is emitted twice: a **provable** version (exact `ℚ` for floats, `ℝ` for transcendentals, `noncomputable` where needed) and a **runnable** `'rn` twin (`Float`, fast). This is why Python's `/` — which is _always_ float division — shows up as `ℚ` in the prove twin and `Float` in the run twin.

```python
7 / 2     # prove twin: (7 : ℚ) /ₚ 2 = 7/2 exactly;   run twin: 3.5 : Float
```

</details>

<details><summary>Numeric coercion — bottom-up, never top-down</summary>

Python's numeric tower is `bool <: int <: float`: a value coerces _up_ only at the operator that mixes it with a wider type, driven by the **operands**, never by the surrounding context. `3 + 0.5` is `float` because `0.5` is; `3` on its own stays `int`. So `TypeInfer` promotes an int only where it actually meets a float (`int ⊔ float = float`), and a variable becomes `float` only if it is genuinely _assigned_ a float — a `-> float` return annotation (context) never forces it. This mirrors Lean: an `Int` stays `Int` and is cast to `ℚ`/`Float` at the mixed operation, not smeared everywhere.

```python
def avg(a: int, b: int):
    return (a + b) / 2   # `/` is float division -> ℚ (prove) / Float (run); a and b stay Int
```

`/` is _always_ float division; `//` is floor division; `%` and `**` follow Python's mixed-numeric rules.

</details>

<details><summary>`PyAny` can't be proved - `pyany_cases` tactic</summary>

`PyAny` makes us _total_ (everything runs), but it is **not** a commutative ring, so `ring`/`nlinarith`/`taste?` die on it — a boxed function can't be proved. That's why boxing is a _last resort_: infer a concrete type wherever possible, box only the residue, and in prove mode a linter warns at every `PyAny` binder ("annotate the type to prove"). Provability is the whole point of the project, so we protect it.

</details>

<details><summary>Object Oriented Programming</summary>

OOP is handled like namespaces. The `__init__` function is used to create the structure of the class, and the methods are added as functions under the namespace of the class. For example, a class `A` with a method `foo` will be modelled as a structure `A` with a function `foo` under the namespace of `A`. The methods can be called using the dot notation, like `A.foo()`.

Supported: `__init__`, methods, `@staticmethod`/`@classmethod`/`@property`, dunder operators, and single and multiple inheritance. By default classes have value semantics, so a mutating method rebuilds and reassigns the object. Pass `--heap` to opt into reference semantics, where instances alias like real Python objects (trees, linked lists). Highly dynamic tricks (monkey-patching, metaclasses, attributes added outside `__init__`) are not supported.

</details>

<details><summary>Exceptional Handling and IO</summary>

`try`/`except`/`raise` live in the `PyExcept` monad, and `print`/`input` are `IO`. You'll notice the wrapper often carries a `_` blank return type — that's on purpose: Lean _infers_ it. When the returns agree it becomes the concrete type (provable); when they disagree the function is boxed and the `_` becomes `PyAny`, so `try: return 1 / except: return "err"` just works (each branch coerces to `PyAny`).

```python
def describe(x):
    try:
        return x            # int
    except ValueError:
        return "negative"   # str   ->  def describe : Int -> PyExcept PyAny
```

</details>

<details><summary>Nested Functions & Closures</summary>

A **closure** is a nested function that reads a variable from the enclosing one — a _free variable_ it "closes over":

```python
def make_adder(n):
    def add(x):
        return x + n     # n is free in `add`; it belongs to make_adder
    return add
make_adder(5)(3)         # 8 — the returned `add` still remembers n = 5
```

**The Lean problem:** you can't just move `add` to the top level (it would lose `n`), and Lean has no mutable enclosing scope to point back at.

**How we deal — lambda lifting.** Every captured variable becomes an extra parameter of a **sibling `private partial def`** — `_make_adder'add := fun x n ↦ x + n` — passed at each call site (what's lifted is exactly `(names the inner reads) ∩ (names the outer binds)`; builtins/globals fall outside it). When the closure **escapes as a value** — returned, or a decorator's wrapper — we emit a genuine Lean closure that partial-applies the sibling with the captures baked in: `make_adder := fun n ↦ fun x ↦ _make_adder'add x n`. So returned closures, **currying**, and **decorators** all work, and stay **provable** — the sibling keeps its `[simp, taste_ingr]` tag, so `assert make_adder(5)(3) == 8` is proved automatically on conversion. (An un-inferable returned-closure param falls back to `PyAny`.)

**Mutation** (`nonlocal ans; ans += 1`) is _threaded_: the capture is both a parameter and part of the return, each call rebinding it. The one genuinely hard case is a closure that mutates a captured cell **and escapes** (a stateful `counter()`), which needs a real reference cell — still to come.

We use a sibling `private partial def` (not `where`/`let rec`, which would force the _outer_ def `partial` and lose its provability). It all lives in `PyGens/Transform/ClosureConvert.lean`.

</details>

<details><summary>Generators & <code>yield</code></summary>

A **generator** is a function that `yield`s a lazy stream of values. We **materialise it to a `List`**: the body is rewritten to build and return a list, so every consumer (`for x in g()`, `list(g())`, `sum(g())`, comprehensions) just sees an ordinary `List` handled by the existing `PyIterable` protocol — no new consumer machinery.

```python
def squares(n):
    for i in range(n):
        yield i * i          #  ->  __gen'acc.append(i * i)
list(squares(4))             # [0, 1, 4, 9]
```

Per generator, `yield e` → `acc.append(e)`, `yield from it` → `acc.extend(it)`, and `return` → `return acc` (in a generator, `return` just _stops_); the body is wrapped with `acc = []` … `return acc`. The `append`/`for`/`while` value-semantics threading is reused as-is. It lives in `PyGens/Transform/GeneratorLower.lean` and runs _before_ type inference, so the accumulator gets a real element type — which is what makes **recursive** generators (`yield from inorder(node.left)`, backtracking `subsets`/`permutations`) and generator **pipelines** (`for x in doubled(evens(data))`) work. (Materialisation is eager, so an _infinite_ generator consumed lazily won't terminate.)

</details>

<details><summary>Sequence backing: <code>List</code> to prove, <code>Array</code> to run</summary>

A Python `list` is a dynamic array — O(1) amortized `append`, O(1) index — but a `List α`-backed `xs = xs ++ [v]` is O(n) and `xs[i]` is O(i), so an append/index loop becomes **O(n²)**. We keep _both_ backings and use each where it wins. The **provable** twin (`fn`) stays `List α`: it is an inductive type with a free induction principle, so `taste?`/`mvcgen`, `omega`, and Mathlib's lemma library work naturally. The **runnable** twin (`fn'rn`) backs a `list` with `Array α` wherever every use is Array-portable, giving **O(1)** append/index.

That O(1) is Lean 4's reference-counting model — "functional but in-place" (FBIP): `Array.push`/`set!`/`get!` mutate in place when the array is uniquely owned, which the codegen's threaded mutation (`xs := pyArrayAppend xs v`, rebinding the same name) guarantees. See Ullrich & de Moura, _[Counting Immutable Beans](https://arxiv.org/abs/1908.05647)_ (IFL 2019) and Reinking, Xie, de Moura & Leijen, _[Perceus: Garbage Free Reference Counting with Reuse](https://www.microsoft.com/en-us/research/uploads/prod/2020/11/perceus-tr-v1.pdf)_ (PLDI 2021). Because `Array α` is _defined as_ `{ toList : List α }`, the two twins are the same value in two representations — not divergent implementations.

The choice is **per value**, decided at compile time (`List.toArray`/`Array.toList` are each O(n), so flipping per-operation would reintroduce O(n²)): `Array` by default (wins build-by-`append` + random index), `List` fallback for a value dominated by prepend / `insert(0,·)` / `pop(0)` (where `List` is O(n) and `Array` O(n²)) or by any op not ported to `Array`. Details in [`PastaLean/README.md`](./PastaLean/README.md#sequence-backing-list-prove-vs-array-run).

```python
def f(n):
    xs = []
    for i in range(n): xs.append(i)   # fn'rn: Array push, O(1)   |  fn: List ++, provable
    return sum(xs[i] for i in range(n))
```

</details>

<details><summary>Python Decorators</summary>

Python decorators are functions that modify the behaviour of other functions (`@d def f` means `f = d(f)`). A user-defined decorator is lowered by emitting the undecorated function and binding the decorated name to the application. Transparent decorators (`@cache`, `@staticmethod`, `@classmethod`, `@property`) leave the function's value unchanged. For example:

```python
def double(f):
    def w(x: int) -> int:
        return 2 * f(x)
    return w

@double
def inc(x: int) -> int:
    return x + 1
```

```lean
private def _double'w := fun (x : Int) ↦ fun (f : Int → Int) ↦ (2 : Int) *ₚ f x
def double := fun (f : Int → Int) ↦ fun (x : Int) ↦ _double'w x f
def inc'undecorated := fun (x : Int) ↦ x +ₚ (1 : Int)
def inc := double inc'undecorated
```

`TypeInfer` unifies the decorator's parameter with the function it decorates, so `f : Int → Int` above needs no annotation. Multiple decorators stack bottom-up, the one nearest the `def` first (`@a @b def f` is `a(b(f))`); see `example_scripts/general/decorators.py`.
You can declare your own decorators in Python or use commonly supported OOP/library decorators like `@staticmethod`, `@classmethod`, `@property`, etc. We support a few of them, and you can add more by writing Lean definitions for them and adding them.

</details>

<details><summary><code>@cache</code> / <code>@lru_cache</code> memoization</summary>

`@cache`/`@lru_cache` are value-transparent (memoization recomputes to the same result) but performance-critical: naive recursion recomputes exponentially. The **runnable** twin memoizes so exponential `@cache` DP runs in polynomial time; the **provable** twin stays the plain pure recursion (so it is still provable). The run twin is emitted as a `StateM`-threaded worker that shares one `HashMap` cache across the recursion, plus a pure wrapper that seeds a fresh cache per top-level call:

```lean
partial def fib'memo'rn : Int → StateM (Std.HashMap Int Int) Int := fun (n : Int) => do
  match (← get)[n]? with
  | some v => return v
  | none => let v ← (do if n < 2 then return n
                        else return ((← fib'memo'rn (n-1)) + (← fib'memo'rn (n-2))))
            modify (·.insert n v); return v
def fib'rn : Int → Int := fun (n : Int) => (fib'memo'rn n).run' ∅
```

Recursive self-calls in the body are lowered to `(← fib'memo'rn …)`, so the recursion threads the shared cache; `do`-notation hoists each `(←…)` to a bind. This is pure (no `unsafe`/global ref, so it runs under `lean --run` and native alike). It turns exponential recomputation into linear — the complexity-theoretic backing for memoization is Avanzini & Dal Lago, _[On Sharing, Memoization, and Polynomial Time](https://arxiv.org/abs/1501.00894)_ (Information and Computation, 2017).

**Coverage.** Params of type `int`/`bool`/`str` (a `Hashable`/`BEq` key); one param keys directly, several key on the tuple `(a, b, …) : A × B × …`. The common competitive-programming shape — a **nested `@cache dfs(i, j, …)`** (multi-arg, often capturing the grid/array) — works: closure-conversion lifts the `dfs` to a sibling def whose captures become trailing params, and the cache is keyed on the **original** params only (a capture is constant across the recursion and may be a non-hashable container, so it's threaded through but not keyed). What isn't memoised **falls back to the plain recursive def** (correct, just not faster): a self-call inside a ternary / `and` / `or` / lambda / comprehension (a `(←…)` can't hoist out of a lazily-evaluated position) or a param whose type isn't inferred. `example_scripts/general/decorators.py` exercises the memoised path.

</details>

...and many, many more small annoying features. [`docs/resources/design-choices.md`](./docs/resources/design-choices.md) walks through all of them.

## Type Inference (TypeInfer)

Python is dynamically typed, but Lean needs types. `TypeInfer` is PastaLean's type-inference engine: it runs over the Python AST before code generation and assigns every parameter, return, variable and field a type from a single `PyType` lattice, so untyped Python can be lowered to well-typed Lean. It also runs over a whole repository, flowing types across files and imports.

It is built as its own Mathlib-free Lean binary, so you can use it on its own — as a fast static type annotator for Python, independent of the transpiler:

```bash
lake build typeinfer

pastalean typeinfer script.py                 # print the source with inferred annotations
pastalean typeinfer script.py -o out.py       # write annotated source to a file
pastalean typeinfer script.py --format stub   # emit a .pyi stub instead
pastalean typeinfer script.py --coverage      # per-dimension type-coverage report
pastalean typeinfer script.py --check         # type-check it: Lean-style errors, exit 1 if any
pastalean typeinfer my_project/               # repo mode: annotate a whole project
```

On TypeEvalPy it is the top-scoring static tool on the micro set and leads on return and parameter facts on the autogen set; on the repository-level TypyBench it leads every accuracy metric against the other inference-capable tools while being the fastest at repository scale. The lattice, the inference algorithm and the theorems proved about it are documented at [TypeInfer](https://siddhartha-gadgil.github.io/PastaLean/typeinfer/); the full tables are under [Benchmarks](https://siddhartha-gadgil.github.io/PastaLean/benchmarks/).

## Verifying with contracts (and how postcondition proving can fail)

Annotate a Python function with `Requires`/`Ensures` (plus `Invariant`/`Decreases`/`Assert`) and PastaLean turns it into a Hoare-triple spec on the provable twin, then tries to discharge it with `taste?`/`mvcgen`.

**A compiling spec is not a proved spec, and a postcondition can be flat-out false** — in which case no proof exists:

```python
def missingNumber(arr: list[int]) -> int:
    Requires(len(arr) >= 1)
    Requires((arr[-1] - arr[0]) % len(arr) == 0)
    # ⚠️ FALSE as a postcondition. It only holds when `arr` is a genuine arithmetic
    #    progression missing exactly one term — which the two Requires do NOT capture.
    Ensures(min(arr[0], arr[-1]) <= Result() <= max(arr[0], arr[-1]))
    return (arr[0] + arr[-1]) * (len(arr) + 1) // 2 - sum(arr)
```

At `arr = [0, 50, -99]` both `Requires` hold and the function returns `-149`, below `min(0, -99)`. The `_spec` theorem will sit there with a `sorry` forever: the contract, not the prover, is the bug. The fix is to strengthen the precondition or weaken the postcondition to something true. A _true_ postcondition can also be out of automated reach, which is a different thing and expected.

The contract vocabulary, where to place each marker and how to write a provable function are at [Proving](https://siddhartha-gadgil.github.io/PastaLean/proving/); the failure modes above, worked through, are at [When a proof fails](https://siddhartha-gadgil.github.io/PastaLean/proving/failures/).

### Finding counterexamples

A false contract cannot be proved, so PastaLean looks for a counterexample before it tries: `taste?` runs a short search on every obligation, and `pastalean refute f.py` searches properly. It covers contracts and _property functions_, which is how equivalences are written — brute force against an optimized version:

```
$ pastalean refute max_subarray.py
agree                        REFUTED                  xs = [-1]
                             provable: violates · runnable: violates · CPython: violates · found by prov
                             kernel-checked: theorem agree_counterexample : ¬ type_of% @agree := by refute_at ([-1] : List ℤ)
```

All searching happens in Lean, over the translated program; CPython only executes the witnesses Lean finds. Every witness is judged in all three worlds — the provable twin (exact ℚ), the runnable twin (IEEE floats) and CPython — so a counterexample is classified rather than merely reported: `REFUTED`, `FLOAT_ONLY`, `ROUNDING_SENSITIVE`, `TWIN_DIVERGENCE_*`, `FIDELITY_BUG`, `PARTIALITY_GAP`, `NONTERMINATION`, `PROGRAM_DIFF`. Stdin programs with no contracts are differentially compared instead, optionally against a reference implementation.

Every verdict, the search strategies, the IEEE interval enclosures behind `--float-report` and the stdin mode are at [Refute](https://siddhartha-gadgil.github.io/PastaLean/refute/).

### Float fidelity

The runnable twin computes in Lean's `Float`, IEEE binary64 like a CPython `float`, and the runtime reproduces what Python layers on top of IEEE. Across 93,198 benchmark cases the runnable twin is bit-identical to CPython — same value, or the same exception — on every one. The provable twin's exact ℚ is a different number system by design, which is what the three-world classification above exists to surface.

What the twins guarantee, where exact ℚ and IEEE part company, and what that means for a proof are at [What a proof covers](https://siddhartha-gadgil.github.io/PastaLean/proving/trust/).

## Libraries

A Python library is supported by writing Lean definitions for its API, a `Mapping.lean` from each Python member name to its Lean definition, and a behaviour record saying what each member returns and whether it mutates its argument. No library names live in the code generator, except in the special-call layer. Shims ship for `bisect`, `collections`, `datetime`, `functools`, `hashlib`, `heapq`, `itertools`, `json`, `math`, `numpy`, `operator`, `pandas`, `random`, `re`, `scipy`, `sortedcontainers` and `string` (`pastalean libraries` lists them).

### How to add your own library

Either download a premade Lean library for that Python library, or write the Lean definitions and the mappings yourself. [Libraries/README.md](./Libraries/README.md) has the six library layouts, the registration checklist and the tests a new library is expected to carry; the design and the converted-library story are at [Libraries](https://siddhartha-gadgil.github.io/PastaLean/libraries/).

## Install

You need [elan](https://github.com/leanprover/elan) (the toolchain is pinned by `lean-toolchain`) and [uv](https://docs.astral.sh/uv/) for the Python side. From the repository root:

```bash
lake exe cache get   # fetch prebuilt Mathlib
lake build           # builds the PastaLean runtime and the py2lean backend
uv sync              # Python environment in .venv/
```

To use the runtime as a Lean library, add it to your `lakefile.toml`:

```toml
[[require]]
name = "PastaLean"
git = "https://github.com/siddhartha-gadgil/PastaLean"
rev = "master"
```

Troubleshooting, platform notes and a first translation to check the install: [Installation](https://siddhartha-gadgil.github.io/PastaLean/installation/) and [Getting started](https://siddhartha-gadgil.github.io/PastaLean/getting-started/).

## Using PastaLean everyday

`uv` creates `.venv/` and installs the project and its console script on first use, so there is no separate install step:

```bash
uv sync
uv run pastalean translate prog.py
```

or install it yourself, which additionally puts `pastalean` on your PATH:

```bash
uv pip install -e '.[server]' # drop [server] if you don't want the HTTP API
pastalean translate prog.py
```

### Command line

```bash
pastalean translate prog.py              # Python -> Lean on stdout, then compile-check it
pastalean run       prog.py < input.txt  # translate, compile, execute
pastalean json      prog.py              # dump the intermediate JSON IR
pastalean typeinfer prog.py              # infer Python types (no Lean compile)
pastalean refute    prog.py              # search for a counterexample to its contracts
pastalean batch     example_scripts/commands -o out/ --check   # many files, one warm backend
pastalean serve                          # web playground + HTTP API
pastalean libraries                      # Python libs with a Lean shim
```

`translate` and `run` also accept the LLM source rewrites `-r/--redesign` (restructure for provability) and `-c/--contracts` (insert Requires/Ensures/Invariant); both write the transformed program to a sibling `.py` so you can read what the model produced. Every subcommand with every flag is at [CLI](https://siddhartha-gadgil.github.io/PastaLean/cli/).

#### Type checking

`pastalean typeinfer --check` type-checks instead of inferring: the Lean checker reports every annotation the body contradicts and every slot whose uses no single type satisfies, and exits non-zero when the file is not clean. Errors read like Lean's, because what is really being checked is the Lean the transpiler would emit — the Python type rides along as a line comment:

```
prog.py:4:11: error: type mismatch
  total.n
has type
  String  -- python: str
but is expected to have type
  Int     -- python: int
```

`--format github|list|sarif` for CI, and `--unresolved` for the other CI mode (slots left untyped). On a 195-mutant seeded-error benchmark it catches the most of the six checkers compared with no error on the unmodified programs, and on the mypy_primer project list it emits one diagnostic per ~285 files. The rules it applies, the exact layer and the precision measurements are at [Type checking](https://siddhartha-gadgil.github.io/PastaLean/typeinfer/type-checking/).

### HTTP API

```bash
pastalean serve                 # reachable from the LAN; prints this machine's URL
pastalean serve --no-ip         # localhost only
```

This serves a web playground — paste Python, press **Translate**, see the generated Lean with highlighting and any compile errors; **Insert contracts** runs the LLM pre-pass and shows the annotated Python in its own box — and an HTTP API on port `6789`:

```bash
curl -s localhost:6789/translate -H 'content-type: application/json' \
     -d '{"source": "def f(x: int) -> int:\n    return x + 1\n"}'
```

Invalid Python returns HTTP 400. One Lean backend serves every request and translation drives process-wide state, so requests are serialised behind a lock: this is a single-worker service by construction.

### Python API

```python
import pastalean

result = pastalean.translate_file("prog.py", mode="run")
if result.ok:
    print(result.lean_code)

# Many files, one Lean boot:
with pastalean.Session(target="command", mode="run") as session:
    for result in session.translate_files(paths):
        ...
```

Booting the backend imports Mathlib, so a `Session` is much faster than one process per file. `pastalean.compile_check` and `pastalean.run_program` take Lean text and shell out to `lake env lean`.

### MCP server and skill (LLM-driven verification)

`pastalean mcp` runs a [Model Context Protocol](https://modelcontextprotocol.io) server over stdio, so an LLM client can verify Python logic itself: write contracts, translate, prove the emitted theorems, and get a verdict it cannot game. `verify_theorems` is that verdict — it compiles, audits each theorem with `#print axioms` (no `sorry`, no `native_decide`, no extra axioms) and checks every `def` and theorem statement is still exactly what was translated, so only proofs may be added. Install with `uv pip install -e '.[mcp]'`; the repo's `.mcp.json` registers the server automatically.

The matching skill, `.claude/skills/verify-python/SKILL.md`, gives the workflow: contracts → translate → prove only the proofs → `verify_theorems` → differential check → an honest report. Every tool, with its arguments and what it returns, is at [MCP server](https://siddhartha-gadgil.github.io/PastaLean/mcp/).

## Testing

PastaLeanCheck (PALC) (pronounced "pal" + "ack", like PAL Acknowledge) is the testing framework. It translates every Python program under `example_scripts/` in one warm pass and compile-checks the generated Lean in-process. Each file gets a verdict (`OK`, `CONVERT_FAIL`, `COMPILE_FAIL` or `UNSUPPORTED`), and any non-`OK` fails the run. There are no golden files: the Lean elaborator is the oracle.

```bash
lake test                       # everything
lake exe palc <file.py | dir>   # one file or directory
```

To add coverage, drop a representative `.py` into the matching `example_scripts/` subdirectory.

## Reproducing the paper results

Every table and figure in the paper can be regenerated from this repo. [`REPRODUCE.md`](./REPRODUCE.md) is the full guide: one command per experiment, each naming the paper artifact it produces and the file it writes, along with dataset setup, exact flags, the LLM baseline and the contracts/proofs. The harnesses themselves live under `PastaBench/`.

## Contributing

PastaLean is under heavy development, and contributions are very welcome. [`CONTRIBUTING.md`](./CONTRIBUTING.md) covers how to report a bug, what makes a reviewable pull request, and how to build and test.

The short version: keep an issue to one bug, report it as a differential (the Python program, what CPython prints, what PastaLean prints), and talk to us before writing a large multi-commit branch — those get closed, though their findings are recorded as issues and worked through afterwards.

## Documentation

The full documentation is at **<https://siddhartha-gadgil.github.io/PastaLean/>** — every Python construct and the Lean it becomes, the pipeline, TypeInfer, proving and refutation, the libraries, the CLI and the MCP server, plus a generated [API reference](https://siddhartha-gadgil.github.io/PastaLean/api/) for the whole Lean source. The pages are themselves Lean, so every example in them is elaborated against the real runtime when the site is built.

Known limitations, with what each would take to fix, are at [Known gaps](https://siddhartha-gadgil.github.io/PastaLean/known-gaps/).

## Citation

If you use PastaLean in your work, please cite the paper:

```bibtex
@misc{gupta2026pastalean,
  title  = {PastaLean: Deterministic transpilation from Python to Lean for Verification},
  author = {Anirudh Gupta and Petros Markopoulos and Siddhartha Gadgil},
  year   = {2026},
  eprint = {2610.34205},
  archivePrefix = {arXiv},
  url    = {https://arxiv.org/abs/2610.34205}
}
```

Questions, feature requests, or integrating PastaLean into a larger system: open an
[issue](https://github.com/siddhartha-gadgil/PastaLean/issues) or a
[discussion](https://github.com/siddhartha-gadgil/PastaLean/discussions).
