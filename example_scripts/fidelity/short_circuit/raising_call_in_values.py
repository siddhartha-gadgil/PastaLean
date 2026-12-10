# The function that raises for a negative argument, in a later operand of and/or and in a branch or the test of a
# conditional expression whose value is bound or returned: only the part Python evaluates runs.
def check(x: int) -> bool:
    if x < 0:
        raise ValueError("negative")
    return x % 2 == 0


def as_int(b: bool) -> int:
    if b:
        return 1
    return 0


def value_and(x: int) -> int:
    r = x >= 0 and check(x)
    return as_int(r)


def value_or(x: int) -> int:
    r = x < 0 or check(x)
    return as_int(r)


def value_nested(x: int) -> int:
    r = x > -5 and (x < 0 or check(x))
    return as_int(r)


def return_and(x: int) -> bool:
    return x >= 0 and check(x)


def return_or(x: int) -> bool:
    return x < 0 or check(x)


def conditional_then(x: int) -> int:
    r = check(x) if x >= 0 else False
    return as_int(r)


def conditional_else(x: int) -> int:
    r = False if x < 0 else check(x)
    return as_int(r)


def conditional_return(x: int) -> bool:
    return check(x) if x >= 0 else False


def conditional_test(x: int) -> int:
    return 7 if check(x * x) else 8


def main():
    for x in [-1, 0, 3, 12]:
        try:
            print("value_and", x, value_and(x))
        except ValueError:
            print("value_and", x, "ERR")
    for x in [-1, 0, 3, 12]:
        try:
            print("value_or", x, value_or(x))
        except ValueError:
            print("value_or", x, "ERR")
    for x in [-1, 0, 3, 12]:
        try:
            print("value_nested", x, value_nested(x))
        except ValueError:
            print("value_nested", x, "ERR")
    for x in [-1, 0, 3, 12]:
        try:
            print("return_and", x, return_and(x))
        except ValueError:
            print("return_and", x, "ERR")
    for x in [-1, 0, 3, 12]:
        try:
            print("return_or", x, return_or(x))
        except ValueError:
            print("return_or", x, "ERR")
    for x in [-1, 0, 3, 12]:
        try:
            print("conditional_then", x, conditional_then(x))
        except ValueError:
            print("conditional_then", x, "ERR")
    for x in [-1, 0, 3, 12]:
        try:
            print("conditional_else", x, conditional_else(x))
        except ValueError:
            print("conditional_else", x, "ERR")
    for x in [-1, 0, 3, 12]:
        try:
            print("conditional_return", x, conditional_return(x))
        except ValueError:
            print("conditional_return", x, "ERR")
    for x in [-1, 0, 3, 12]:
        try:
            print("conditional_test", x, conditional_test(x))
        except ValueError:
            print("conditional_test", x, "ERR")


if __name__ == "__main__":
    main()
