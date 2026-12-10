# One-element tuples work as set members and as dictionary keys.
from typing import Dict, Set, Tuple


def contains_added(s: str) -> int:
    seen: Set[Tuple[str]] = set()
    seen.add((s,))
    if (s,) in seen:
        return 1
    return 0


def contains_other(s: str) -> int:
    seen: Set[Tuple[str]] = set()
    seen.add((s,))
    if (s + "x",) in seen:
        return 1
    return 0


def lookup(s: str) -> int:
    d: Dict[Tuple[str], int] = {}
    d[(s,)] = 1
    return d[(s,)]


def main():
    for s in ["a", "ab", "", "xyz"]:
        print(contains_added(s), contains_other(s), lookup(s))


if __name__ == "__main__":
    main()
