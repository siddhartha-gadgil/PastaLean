# A `Tuple[str, ...]` local or result holds a tuple, so it prints with parentheses.
from typing import Tuple


def with_extra(extra: str) -> Tuple[str, ...]:
    return ("base", extra)


def show(a: str, b: str):
    t: Tuple[str, ...] = (a, b)
    print(t)
    print(t[0] + "|" + t[1])
    x = with_extra(a + b)
    print(x)
    total = 0
    for k in with_extra(b):
        total += len(k)
    print(total)


def main():
    show("a", "b")
    show("left", "right")
    show("", "xyz")


if __name__ == "__main__":
    main()
