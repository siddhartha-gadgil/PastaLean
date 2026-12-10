# A contract wrapper whose Ensures reads a list parameter after a callee has shortened it with a slice assignment.
from contracts import *


def keep_head(xs: list[int], n: int) -> int:
    xs[n:] = []
    return len(xs)


def head_of(xs: list[int], n: int) -> list[int]:
    return (keep_head(xs, n), xs)[1]


def check_head_of(xs: list[int], n: int) -> int:
    Requires(n >= 0 and len(xs) > n)
    Ensures(len(xs) == n)
    return len(head_of(xs, n))


def main():
    lists = [[1, 2, 3, 4], [5, 6], [9, 9, 9], [1, 2, 3], [4, 5, 6, 7, 8], [10, 11], [2, 4, 6, 8], [7, 7]]
    counts = [2, 0, 1, 2, 3, 1, 3, 0]
    for i in range(len(lists)):
        out = head_of(lists[i], counts[i])
        print(i, len(out), sum(out))


if __name__ == "__main__":
    main()
