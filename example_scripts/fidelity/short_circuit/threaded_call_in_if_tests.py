# A function that appends to its list argument, called in a later operand of `and`/`or` in if and elif tests: it
# runs only when the operands before it leave the result open, so the list holds exactly those calls.
from typing import List


def record(log: List[int], x: int) -> bool:
    log.append(x)
    return x % 2 == 0


def if_and(x: int, log: List[int]) -> int:
    if x > 0 and record(log, x):
        return 1
    return 0


def if_or(x: int, log: List[int]) -> int:
    if x <= 0 or record(log, x):
        return 1
    return 0


def elif_and(x: int, log: List[int]) -> int:
    if x < -5:
        return 0
    elif x > 0 and record(log, x):
        return 1
    return 2


def nested(x: int, log: List[int]) -> int:
    if x > 0 and (x < 10 or record(log, x)):
        return 1
    return 0


def mixed(x: int, log: List[int]) -> int:
    if x <= 0 or x > 5 and record(log, x):
        return 1
    return 0


def three_and(x: int, log: List[int]) -> int:
    if x > 0 and x % 4 == 0 and record(log, x):
        return 1
    return 0


def three_or(x: int, log: List[int]) -> int:
    if x < 0 or x == 3 or record(log, x):
        return 1
    return 0


def with_else(x: int, log: List[int]) -> int:
    if x > 0 and record(log, x):
        r = 1
    else:
        r = 2
    return r


def negated(x: int, log: List[int]) -> int:
    if not (x > 0 and record(log, x)):
        return 1
    return 0


def main():
    xs = [-1, 0, 3, 12]
    log: List[int] = []
    for x in xs:
        print("if_and", x, if_and(x, log))
    print("if_and", log)
    log = []
    for x in xs:
        print("if_or", x, if_or(x, log))
    print("if_or", log)
    log = []
    for x in xs:
        print("elif_and", x, elif_and(x, log))
    print("elif_and", log)
    log = []
    for x in xs:
        print("nested", x, nested(x, log))
    print("nested", log)
    log = []
    for x in xs:
        print("mixed", x, mixed(x, log))
    print("mixed", log)
    log = []
    for x in xs:
        print("three_and", x, three_and(x, log))
    print("three_and", log)
    log = []
    for x in xs:
        print("three_or", x, three_or(x, log))
    print("three_or", log)
    log = []
    for x in xs:
        print("with_else", x, with_else(x, log))
    print("with_else", log)
    log = []
    for x in xs:
        print("negated", x, negated(x, log))
    print("negated", log)


if __name__ == "__main__":
    main()
