# A `Tuple[str, ...]` parameter, default and result is a sequence of any length, one member included.
from typing import List, Tuple


def count_kinds(kinds: Tuple[str, ...]) -> int:
    n = 0
    for kind in kinds:
        n += 1
    return n


def count_default(kinds: Tuple[str, ...] = ("passed_checks",)) -> int:
    n = 0
    for kind in kinds:
        n += 1
    return n


def last_len(kinds: Tuple[str, ...]) -> int:
    m = 0
    for kind in kinds:
        m = len(kind)
    return m


def with_extra(extra: str) -> Tuple[str, ...]:
    return ("base", extra)


def labels(extra: str) -> List[str]:
    out: List[str] = []
    for k in with_extra(extra):
        out.append(k)
    return out


def main():
    print(count_kinds(("passed_checks",)))
    print(count_kinds(kinds=("passed_checks",)))
    print(count_kinds(("a", "bc")))
    print(count_default())
    print(count_default(("x", "y", "z")))
    print(last_len(kinds=("passed_checks",)))
    print(labels("more"))


if __name__ == "__main__":
    main()
