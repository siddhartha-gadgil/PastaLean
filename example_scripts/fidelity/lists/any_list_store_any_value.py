# An element read from a List[Any] and stored by index into the same list prints as CPython prints it, in the list and alone.
from typing import Any, List


def main():
    xs: List[Any] = ["x", 0, 7]
    xs[1] = xs[2]
    print(xs)
    print(xs[1])


if __name__ == "__main__":
    main()
