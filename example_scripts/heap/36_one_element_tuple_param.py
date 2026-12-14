# A `Tuple[...]` parameter is an immutable value under --heap: a one-element tuple display (a one-item
# list) passes to a `Tuple[str]` parameter directly, and a longer display passes to a `Tuple[str, ...]`
# parameter as the list of its members.
from typing import Tuple


def same(t: Tuple[str], u: Tuple[str]) -> bool:
    return t == u


def count_kinds(kinds: Tuple[str, ...]) -> int:
    n = 0
    for kind in kinds:
        n += 1
    return n


if __name__ == "__main__":
    print(same(("a",), ("a",)))  # True
    print(same(("a",), ("b",)))  # False
    print(count_kinds(("only",)))  # 1
    print(count_kinds(("x", "y")))  # 2
