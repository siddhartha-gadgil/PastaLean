# Fixed-arity tuples keep their shape: unpacking, per-slot projection, printing and ordering.
from typing import List, Tuple

NAMES = ("RUST_LOG", "HOME", "PATH")


def unpack_names() -> str:
    a, b, c = NAMES
    return a + "|" + b + "|" + c


def mixed_projection() -> str:
    t = (1, "a", 3)
    return str(t[0]) + t[1] + str(t[2])


def int_stats() -> str:
    t = (3, 1, 4, 1, 5, 9, 2)
    total = 0
    for x in t:
        total += x
    return str(total) + " " + str(max(t)) + " " + str(min(t))


def order(xs: List[Tuple[str, int]]) -> List[Tuple[str, int]]:
    return sorted(xs)


def main():
    print(unpack_names())
    print(mixed_projection())
    print(int_stats())
    print((1, 2))
    pairs: List[Tuple[str, int]] = [("pear", 2), ("apple", 9), ("apple", 2), ("zebra", 0), ("pear", 1)]
    for p in order(pairs):
        print(p[0], p[1])


if __name__ == "__main__":
    main()
