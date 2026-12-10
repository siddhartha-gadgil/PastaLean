# A `Tuple[int, ...]` value can be padded with zeros: the items stay and the length grows.
from typing import Tuple


def padded(parts: Tuple[int, ...], width: int) -> Tuple[int, ...]:
    return parts + (0,) * (width - len(parts))


def main():
    for n in range(2, 7):
        p = padded((1, 2), n)
        print(n, len(p), sum(p))


if __name__ == "__main__":
    main()
