# Inside `apply_all`, the parameter `double` hides the imported function of the same name.
from typing import Callable

from ops import double


def apply_all(double: Callable[[int], int], xs: list[int]) -> list[int]:
    out: list[int] = []
    for x in xs:
        out.append(double(x))
    return out


def triple(n: int) -> int:
    return n * 3


def main():
    print(apply_all(double, [1, 2, 3]))
    print(apply_all(triple, [1, 2, 3]))
    print(double(10))


if __name__ == "__main__":
    main()
