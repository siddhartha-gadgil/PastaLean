# `Implies(a, b)` is material implication from the contracts shim. It had no Lean mapping, so any
# contract naming it degraded the WHOLE function to a placeholder — a conditional postcondition,
# the natural shape for a guarded claim, could not be written at all.
from pastalean.contracts import *
from typing import List


def clamp_low(xs: List[int], lo: int) -> int:
    Requires(len(xs) > 0)
    Ensures(Implies(Result() >= lo, Result() == max(xs)))
    Ensures(Implies(Result() < lo, Result() == lo))
    m = max(xs)
    if m < lo:
        return lo
    return m


# Nested, and over a non-Bool (Python truthiness): `Implies(xs, ...)` reads the list as a condition.
def first_or_zero(xs: List[int]) -> int:
    Ensures(Implies(xs, Implies(len(xs) > 0, Result() == xs[0])))
    Ensures(Implies(not xs, Result() == 0))
    if len(xs) == 0:
        return 0
    return xs[0]
