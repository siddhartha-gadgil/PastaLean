# The appending function in a later operand of a while test (with and without else), a while test that calls a
# list-mutating function on its own, and an if inside a for loop: each test runs it only when Python would.
from typing import List


def record(log: List[int], x: int) -> bool:
    log.append(x)
    return x % 2 == 0


def count_up(log: List[int]) -> int:
    log.append(len(log))
    return len(log)


def while_and(x: int, log: List[int]) -> int:
    n = 0
    while n < 3 and record(log, x):
        n = n + 1
    return n


def while_or(limit: int, log: List[int]) -> int:
    n = 0
    while n < limit or record(log, n):
        n = n + 1
    return n


def while_else(x: int, log: List[int]) -> int:
    n = 0
    while n < 3 and record(log, x):
        n = n + 1
        if x == 4 and n == 2:
            break
    else:
        n = n + 100
    return n


def while_plain(log: List[int]) -> int:
    n = 0
    while count_up(log) < 4:
        n = n + 1
    return n


def for_guard(xs: List[int], log: List[int]) -> int:
    total = 0
    for x in xs:
        if x > 0 and record(log, x):
            total = total + x
    return total


def main():
    log: List[int] = []
    for x in [2, 3]:
        print("while_and", x, while_and(x, log))
    print("while_and", log)
    log = []
    for limit in [3, 2]:
        print("while_or", limit, while_or(limit, log))
    print("while_or", log)
    log = []
    for x in [2, 3, 4]:
        print("while_else", x, while_else(x, log))
    print("while_else", log)
    log = []
    n = while_plain(log)
    print("while_plain", n, log)
    log = []
    total = for_guard([-1, 0, 3, 12, 6], log)
    print("for_guard", total, log)


if __name__ == "__main__":
    main()
