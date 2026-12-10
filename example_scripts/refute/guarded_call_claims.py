# Contracts over a call that appends to a local list, guarded by and/or: under the precondition the call never
# runs, so the claim that it ran is refuted and the claim that it did not is proved.
from typing import List
from contracts import *


def record(log: List[int], x: int) -> bool:
    log.append(x)
    return x % 2 == 0


def ran_after_and(x: int) -> int:
    Requires(x <= 0)
    Ensures(Result() == 1)
    log: List[int] = []
    if x > 0 and record(log, x):
        return 10 + len(log)
    return len(log)


def skipped_after_and(x: int) -> int:
    Requires(x <= 0)
    Ensures(Result() == 0)
    log: List[int] = []
    if x > 0 and record(log, x):
        return 10 + len(log)
    return len(log)


def ran_after_or(x: int) -> int:
    Requires(x <= 0)
    Ensures(Result() == 1)
    log: List[int] = []
    if x <= 0 or record(log, x):
        return len(log)
    return 10 + len(log)


def skipped_after_or(x: int) -> int:
    Requires(x <= 0)
    Ensures(Result() == 0)
    log: List[int] = []
    if x <= 0 or record(log, x):
        return len(log)
    return 10 + len(log)
