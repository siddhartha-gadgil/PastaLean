# A CONTRACTED mutator. A function that mutates its parameters hands them back on the return
# (`annotate_threaded_params`), so its result is the tuple `(value, …mutated)` — and `Result()` names
# the FIRST component, not the whole tuple. `buildMonadicSpec` used to bind `⇓result => …` against
# the tuple, which made every generated spec on such a function ill-typed.
from pastalean.contracts import *
from typing import List


# ONE threaded parameter: the return is the pair `(value, xs)`.
def take_and_clear(xs: List[int]) -> int:
    Requires(len(xs) > 0)
    Ensures(Result() >= 0)
    n = 1
    xs[0] = 0
    return n


# TWO threaded parameters: the return is `(value, xs, ys)`, which Lean nests to the right as
# `(value, (xs, ys))` — so the postcondition binder has to destructure one level further than above.
def move_one(xs: List[int], ys: List[int]) -> int:
    Requires(len(xs) > 0)
    Ensures(Result() >= 0)
    moved = 0
    ys.append(xs[0])
    xs[0] = 0
    moved = moved + 1
    return moved


# A VOID mutator carries no `Result()`: its return is the bare `(xs)`, with no value in front, so the
# spec must NOT try to project one out.
def clear_first(xs: List[int]) -> None:
    Requires(len(xs) > 0)
    xs[0] = 0


# `Requires` reads a parameter's ENTRY value, `Ensures` its EXIT value. Both used to be wrong. A
# pre-loop `x = e` is inlined into the contract so a snapshot local can be named, but the pass had no
# guard that `x` was a LOCAL — so a parameter rebinding, including the `xs = bump(xs)` that threading
# synthesizes from a statement call, was substituted in and the precondition described work the
# function had not done yet. ONE call triggered it; TWO did not, because the name was then assigned
# twice. Both shapes are here because that asymmetry is what pins the bug.
def bump(xs: List[int]) -> None:
    xs[0] = xs[0] + 1


def one_call(xs: List[int]) -> int:
    Requires(len(xs) > 0)
    Ensures(len(xs) > 0)
    bump(xs)
    return 0


def two_calls(xs: List[int]) -> int:
    Requires(len(xs) > 0)
    Ensures(len(xs) > 0)
    bump(xs)
    bump(xs)
    return 0


# The exit value of a mutated parameter has to be BOUND, while a snapshot taken above the contract
# keeps reading the ENTRY value. With the two confused, `sum(xs) == before + 1` collapsed to
# `sum(xs) == sum(xs) + 1` — false, and it compiled because the proof ends in `sorry`.
def grow(xs: List[int]) -> int:
    Requires(len(xs) > 0)
    before = sum(xs)
    Ensures(sum(xs) == before + 1)
    Ensures(Result() >= 0)
    xs[0] = xs[0] + 1
    return 0
