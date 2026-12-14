# A program's own nlargest and nsmallest are called as written, one replacing the heapq import.
from typing import Callable, List
from heapq import nsmallest


def nlargest(n: int, values: List[int], key: Callable[[int], int]) -> List[int]:
    out: List[int] = []
    for v in values:
        if len(out) < n and key(v) > 0:
            out.append(v)
    return out


def nsmallest(n: int, values: List[int], key: Callable[[int], int]) -> List[int]:
    out: List[int] = []
    for v in values:
        if len(out) < n and key(v) < 0:
            out.append(v)
    return out


def shifted(v: int) -> int:
    return v - 4


def main():
    print(nlargest(2, [5, -1, 9, 3, 7], key=shifted))
    print(nlargest(5, [1, 2, 3], key=shifted))
    print(nsmallest(2, [5, 3, 9, -1, 7], key=shifted))
    print(nsmallest(1, [8, 2, 0], key=shifted))


if __name__ == "__main__":
    main()
