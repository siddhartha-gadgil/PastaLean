# `Old(p)` is a mutated parameter's value on ENTRY. Without it a postcondition could only read the
# EXIT value (the bare name), so no claim RELATING the two — "one longer than it was", "the same
# elements" — could be stated at all, and a mutator's whole contract had to stay hand-written.
from pastalean.contracts import *
from typing import List


# The two readings of one name, side by side: `xs` is the exit value, `Old(xs)` the entry value.
def push_one(xs: List[int], v: int) -> int:
    Requires(len(xs) >= 0)
    Ensures(len(xs) == len(Old(xs)) + 1)
    Ensures(sum(xs) == sum(Old(xs)) + v)
    xs.append(v)
    return len(xs)


# `Old()` beside `Result()`: the returned value against the parameter's entry value.
def take_first(xs: List[int]) -> int:
    Requires(len(xs) > 0)
    Ensures(Result() == Old(xs)[0])
    Ensures(len(xs) == len(Old(xs)))
    first = xs[0]
    xs[0] = 0
    return first


# A VOID mutator: `Old()` is what gives it a postcondition worth proving at all.
def double_all(xs: List[int]) -> None:
    Requires(len(xs) > 0)
    Ensures(len(xs) == len(Old(xs)))
    xs[0] = xs[0] * 2


# On a parameter nothing mutates, `Old(n)` and `n` are the same value, and the marker is dropped.
def scale(xs: List[int], n: int) -> int:
    Requires(n > 0)
    Ensures(Result() == Old(n) * 2)
    return n * 2
