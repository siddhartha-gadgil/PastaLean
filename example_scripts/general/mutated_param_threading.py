# TOP-LEVEL mutated-parameter threading. Python passes containers by reference, so a function that
# mutates a parameter in place is visible to its caller; Lean's value semantics are not, so the
# mutated parameter is handed back on the return and every call site rebinds it
# (`annotate_threaded_params` in the driver + `threadTopLevelParams` in ClosureConvert). Before this
# existed a top-level mutator compiled to a silent no-op: `let _ := bump xs v`, mutation discarded.
# The nested-helper case already worked (closure_threading.py); this covers the top-level one.
from typing import List


# The base case: a void mutator. `out` must come back [0, 1, 2], not [].
def bump(xs: List[int], v: int) -> None:
    xs.append(v)


def bump_driver(n: int) -> List[int]:
    out: List[int] = []
    for i in range(n):
        bump(out, i)
    return out


# TRANSITIVE: `outer` never writes `xs` itself — it only passes it to `bump`, so the mutation
# reaches the caller only if threading propagates through the call graph (the driver's fixpoint).
def outer(xs: List[int], v: int) -> None:
    bump(xs, v * 10)


def transitive_driver() -> List[int]:
    acc: List[int] = []
    outer(acc, 1)
    outer(acc, 2)
    return acc


# VALUE + MUTATE: `take` both returns a value and mutates its parameter, so it hands back
# `(value, xs)` and the call site unpacks both — the shape `heappop` needs.
def take(xs: List[int]) -> int:
    first = xs[0]
    xs[0] = -1
    return first


def value_mutate_driver() -> List[int]:
    xs = [7, 8, 9]
    got = take(xs)
    xs.append(got)
    return xs


# An INDEXED write through a parameter (not a method call), inside a loop.
def double_all(xs: List[int]) -> None:
    for i in range(len(xs)):
        xs[i] = xs[i] * 2


def indexed_driver() -> List[int]:
    xs = [1, 2, 3]
    double_all(xs)
    return xs


# A parameter that is only READ must NOT be threaded: `total` stays a plain Int-returning call.
def readonly_sum(xs: List[int]) -> int:
    total = 0
    for x in xs:
        total += x
    return total


# A void mutator that SHRINKS its parameter. Driving a `while` with one is the case that fails
# loudest: an unthreaded call leaves the loop test unchanged, so the program does not print a wrong
# answer, it never terminates.
def drop_first(xs: List[int]) -> None:
    del xs[0]


def main():
    print(bump_driver(3))           # [0, 1, 2]
    print(transitive_driver())      # [10, 20]
    print(value_mutate_driver())    # [-1, 8, 9, 7]
    print(indexed_driver())         # [2, 4, 6]
    print(readonly_sum([1, 2, 3]))  # 6


# The `__main__` guard body is a statement list too, and is lowered by a DIFFERENT generator than a
# function body (`ControlFlow.lean`'s guard branch, not `FuncDef.lean`). So the threaded calls below
# are deliberately written here, at guard level, rather than inside `main`.
if __name__ == "__main__":
    main()
    pending = [1, 2, 3]
    bump(pending, 4)                # statement-position threaded call
    print(pending)                  # [1, 2, 3, 4]
    seen = 0
    while pending:                  # terminates only if `drop_first` rebinds `pending`
        seen += 1
        drop_first(pending)
    print(seen)                     # 4
    held = [5, 6, 7]
    taken = take(held)              # value + mutate, at guard level
    print(taken, held)              # 5 [-1, 6, 7]
