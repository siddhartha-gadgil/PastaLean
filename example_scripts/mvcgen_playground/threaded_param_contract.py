# A CONTRACTED mutator. A function that mutates its parameters hands them back on the return
# (`annotate_threaded_params`), so its result is the tuple `(value, …mutated)` — and `Result()` names
# the FIRST component, not the whole tuple. `buildMonadicSpec` used to bind `⇓result => …` against
# the tuple, which made every generated spec on such a function ill-typed.
from contracts import *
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
