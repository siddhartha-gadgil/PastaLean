# A tuple held in a name, returned by a call, or given by keyword fills a `Tuple[str, ...]` parameter:
# the parameter sees each member in order.
from typing import Tuple


def count_kinds(kinds: Tuple[str, ...]) -> int:
    n = 0
    for kind in kinds:
        n += 1
    return n


def total_len(kinds: Tuple[str, ...]) -> int:
    t = 0
    for kind in kinds:
        t += len(kind)
    return t


def pair(a: str, b: str) -> Tuple[str, str]:
    return (a, b)


def main():
    names = ("ab", "cde")
    print(count_kinds(names), total_len(names))
    print(count_kinds(pair("x", "yz")), total_len(pair("x", "yz")))
    print(count_kinds(kinds=("p", "q", "r")), total_len(kinds=("p", "q", "r")))
    for a, b in [("a", "bb"), ("", "ccc"), ("dd", "")]:
        print(count_kinds((a, b)), total_len((a, b)))


if __name__ == "__main__":
    main()
