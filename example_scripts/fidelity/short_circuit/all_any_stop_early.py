# all and any over a generator that calls a function appending to a list: they stop at the element that decides the
# result, so the list holds only the calls made up to it.
from typing import List


def record(log: List[int], x: int) -> bool:
    log.append(x)
    return x % 2 == 0


def all_even(xs: List[int], log: List[int]) -> bool:
    return all(record(log, x) for x in xs)


def any_even(xs: List[int], log: List[int]) -> bool:
    return any(record(log, x) for x in xs)


def all_pairs(log: List[int]) -> bool:
    return all(record(log, 10 * x + y) for x in [1, 2] for y in [2, 3])


def any_in_test(xs: List[int], log: List[int]) -> int:
    if any(record(log, x) for x in xs):
        return 1
    return 0


def colors_after(n: int, graph: List[List[int]]) -> List[int]:
    color = [0] * n

    def dfs(i: int, c: int) -> bool:
        color[i] = c
        for j in graph[i]:
            if color[j] == c:
                return False
            if color[j] == 0 and not dfs(j, -c):
                return False
        return True

    ok = all(color[i] != 0 or dfs(i, 1) for i in range(n))
    return color + [1 if ok else 0]


def main():
    log: List[int] = []
    r = all_even([2, 4, 5, 6, 8], log)
    print("all_even", r, log)
    log = []
    r = any_even([1, 3, 4, 5], log)
    print("any_even", r, log)
    log = []
    r = all_pairs(log)
    print("all_pairs", r, log)
    log = []
    t = any_in_test([1, 2, 3], log)
    print("any_in_test", t, log)
    print("colors_after", colors_after(5, [[1, 2], [0, 2], [0, 1], [4], [3]]))


if __name__ == "__main__":
    main()
