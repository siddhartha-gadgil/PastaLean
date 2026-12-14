# The same appending function in a later operand of `and`/`or` and in a branch of a conditional expression, where
# the result is a value: bound to a name, returned, passed as an argument, or computed as a statement.
from typing import List


def record(log: List[int], x: int) -> bool:
    log.append(x)
    return x % 2 == 0


def as_int(b: bool) -> int:
    if b:
        return 1
    return 0


def value_and(x: int, log: List[int]) -> int:
    r = x > 0 and record(log, x)
    return as_int(r)


def value_or(x: int, log: List[int]) -> int:
    r = x <= 0 or record(log, x)
    return as_int(r)


def value_nested(x: int, log: List[int]) -> int:
    r = x > 0 and (x < 10 or record(log, x))
    return as_int(r)


def return_and(x: int, log: List[int]) -> bool:
    return x > 0 and record(log, x)


def return_or(x: int, log: List[int]) -> bool:
    return x <= 0 or record(log, x)


def argument_and(x: int, log: List[int]) -> int:
    return as_int(x > 0 and record(log, x))


def conditional_then(x: int, log: List[int]) -> int:
    r = record(log, x) if x > 0 else False
    return as_int(r)


def conditional_else(x: int, log: List[int]) -> int:
    r = False if x <= 0 else record(log, x)
    return as_int(r)


def conditional_both(x: int, log: List[int]) -> int:
    r = record(log, x) if x > 0 else record(log, 1 - x)
    return as_int(r)


def conditional_return(x: int, log: List[int]) -> bool:
    return record(log, x) if x > 0 else False


def conditional_argument(x: int, log: List[int]) -> int:
    return as_int(record(log, x) if x > 0 else False)


def statement_and(x: int, log: List[int]) -> int:
    x > 0 and record(log, x)
    return len(log)


def main():
    xs = [-1, 0, 3, 12]
    log: List[int] = []
    for x in xs:
        print("value_and", x, value_and(x, log))
    print("value_and", log)
    log = []
    for x in xs:
        print("value_or", x, value_or(x, log))
    print("value_or", log)
    log = []
    for x in xs:
        print("value_nested", x, value_nested(x, log))
    print("value_nested", log)
    log = []
    for x in xs:
        print("return_and", x, return_and(x, log))
    print("return_and", log)
    log = []
    for x in xs:
        print("return_or", x, return_or(x, log))
    print("return_or", log)
    log = []
    for x in xs:
        print("argument_and", x, argument_and(x, log))
    print("argument_and", log)
    log = []
    for x in xs:
        print("conditional_then", x, conditional_then(x, log))
    print("conditional_then", log)
    log = []
    for x in xs:
        print("conditional_else", x, conditional_else(x, log))
    print("conditional_else", log)
    log = []
    for x in xs:
        print("conditional_both", x, conditional_both(x, log))
    print("conditional_both", log)
    log = []
    for x in xs:
        print("conditional_return", x, conditional_return(x, log))
    print("conditional_return", log)
    log = []
    for x in xs:
        print("conditional_argument", x, conditional_argument(x, log))
    print("conditional_argument", log)
    log = []
    for x in xs:
        print("statement_and", x, statement_and(x, log))
    print("statement_and", log)


if __name__ == "__main__":
    main()
