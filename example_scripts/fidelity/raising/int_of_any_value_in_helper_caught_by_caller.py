# int() in a helper that takes an Any value raises, and the handler in its caller runs.
from typing import Any


def to_int(x: Any) -> int:
    return int(x)


def code(x: Any) -> int:
    try:
        return to_int(x)
    except ValueError:
        return -1
    except TypeError:
        return -2


def main():
    print(code("12"))
    print(code(" 7 "))
    print(code("x"))
    print(code(""))
    print(code("1.5"))
    print(code([1]))
    print(code(7))
    print(code(3.7))
    print(code(True))


if __name__ == "__main__":
    main()
