# A nested function that appends to a list captured from its enclosing function, called in a later operand of
# `and`/`or` in an if test, a value, and a while test whose first operand ends the loop.
from typing import List


def guarded_if(xs: List[int]) -> List[int]:
    log: List[int] = []

    def mark(x: int) -> bool:
        log.append(x)
        return x % 2 == 0

    out: List[int] = []
    for x in xs:
        if x > 0 and mark(x):
            out.append(x)
    return out + [len(log)]


def guarded_or(xs: List[int]) -> List[int]:
    log: List[int] = []

    def mark(x: int) -> bool:
        log.append(x)
        return x % 2 == 0

    out: List[int] = []
    for x in xs:
        if x <= 0 or mark(x):
            out.append(x)
    return out + [len(log)]


def guarded_value(xs: List[int]) -> List[int]:
    log: List[int] = []

    def mark(x: int) -> bool:
        log.append(x)
        return x % 2 == 0

    out: List[int] = []
    for x in xs:
        ok = x > 0 and mark(x)
        if ok:
            out.append(x)
    return out + [len(log)]


def guarded_while(xs: List[int]) -> List[int]:
    log: List[int] = []

    def mark(x: int) -> bool:
        log.append(x)
        return x % 2 == 0

    out: List[int] = []
    i = 0
    while i < len(xs) and mark(xs[i]):
        out.append(xs[i])
        i = i + 1
    return out + [len(log)]


def main():
    print("guarded_if", guarded_if([-1, 0, 3, 12]))
    print("guarded_or", guarded_or([-1, 0, 3, 12]))
    print("guarded_value", guarded_value([-1, 0, 3, 12]))
    print("guarded_while", guarded_while([2, 4, 6]))
    print("guarded_while", guarded_while([2, 5, 6]))


if __name__ == "__main__":
    main()
