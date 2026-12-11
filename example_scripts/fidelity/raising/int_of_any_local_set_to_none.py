# An Any local set to None reaches int() in a helper: TypeError, caught there or in the caller.
from typing import Any


def checked(x: Any) -> int:
    try:
        return int(x)
    except (TypeError, ValueError):
        return -1


def to_int(x: Any) -> int:
    return int(x)


def from_none() -> int:
    y: Any = None
    return checked(y)


def from_none_unchecked() -> int:
    y: Any = None
    return to_int(y)


def main():
    print(from_none())
    print(checked("5"))
    print(checked("x"))
    try:
        print(from_none_unchecked())
    except TypeError:
        print("TypeError")


if __name__ == "__main__":
    main()
