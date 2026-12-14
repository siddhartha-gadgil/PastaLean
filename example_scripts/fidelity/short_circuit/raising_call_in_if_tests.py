# A function that raises for a negative argument, called in a later operand of and/or in if, elif and while tests
# and in an argument: the operands before it keep it from being called with a negative number.
def check(x: int) -> bool:
    if x < 0:
        raise ValueError("negative")
    return x % 2 == 0


def check_count(n: int) -> bool:
    if n >= 3:
        raise ValueError("too many")
    return True


def if_and(x: int) -> int:
    if x >= 0 and check(x):
        return 1
    return 0


def if_or(x: int) -> int:
    if x < 0 or check(x):
        return 1
    return 0


def elif_and(x: int) -> int:
    if x > 100:
        return 5
    elif x >= 0 and check(x):
        return 1
    return 2


def nested(x: int) -> int:
    if x > -5 and (x < 0 or check(x)):
        return 1
    return 0


def mixed(x: int) -> int:
    if x < 0 or x > 5 and check(x):
        return 1
    return 0


def three_and(x: int) -> int:
    if x >= -1 and x >= 0 and check(x):
        return 1
    return 0


def as_int(b: bool) -> int:
    if b:
        return 1
    return 0


def argument_and(x: int) -> int:
    return as_int(x >= 0 and check(x))


def while_and() -> int:
    n = 0
    while n < 3 and check_count(n):
        n = n + 1
    return n


def main():
    for x in [-1, 0, 3, 12]:
        try:
            print("if_and", x, if_and(x))
        except ValueError:
            print("if_and", x, "ERR")
    for x in [-1, 0, 3, 12]:
        try:
            print("if_or", x, if_or(x))
        except ValueError:
            print("if_or", x, "ERR")
    for x in [-1, 0, 3, 12]:
        try:
            print("elif_and", x, elif_and(x))
        except ValueError:
            print("elif_and", x, "ERR")
    for x in [-1, 0, 3, 12]:
        try:
            print("nested", x, nested(x))
        except ValueError:
            print("nested", x, "ERR")
    for x in [-1, 0, 3, 12]:
        try:
            print("mixed", x, mixed(x))
        except ValueError:
            print("mixed", x, "ERR")
    for x in [-1, 0, 3, 12]:
        try:
            print("three_and", x, three_and(x))
        except ValueError:
            print("three_and", x, "ERR")
    for x in [-1, 0, 3, 12]:
        try:
            print("argument_and", x, argument_and(x))
        except ValueError:
            print("argument_and", x, "ERR")
    try:
        print("while_and", while_and())
    except ValueError:
        print("while_and", "ERR")


if __name__ == "__main__":
    main()
