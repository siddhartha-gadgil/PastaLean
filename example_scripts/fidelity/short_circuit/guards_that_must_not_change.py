# Guards that need no change: a pure callee, an appending callee whose guard is always true, an appending callee in
# the first operand (always called), and the guard written as a nested if.
from typing import List


def even(x: int) -> bool:
    return x % 2 == 0


def record(log: List[int], x: int) -> bool:
    log.append(x)
    return x % 2 == 0


def pure_if(x: int) -> int:
    if x > 0 and even(x):
        return 1
    return 0


def pure_value(x: int) -> bool:
    return x <= 0 or even(x)


def always_called(xs: List[int], log: List[int]) -> int:
    count = 0
    for x in xs:
        if x > -100 and record(log, x):
            count = count + 1
    return count


def first_operand(xs: List[int], log: List[int]) -> int:
    count = 0
    for x in xs:
        if record(log, x) and x > 0:
            count = count + 1
    return count


def nested_if_guard(n: int, graph: List[List[int]]) -> bool:
    color = [0] * n

    def dfs(i: int, c: int) -> bool:
        color[i] = c
        for j in graph[i]:
            if color[j] == c:
                return False
            if color[j] == 0:
                if not dfs(j, -c):
                    return False
        return True

    return all(color[i] != 0 or dfs(i, 1) for i in range(n))


def main():
    for x in [-1, 0, 3, 12]:
        print("pure_if", x, pure_if(x))
    for x in [-1, 0, 3, 12]:
        print("pure_value", x, pure_value(x))
    log: List[int] = []
    c = always_called([-1, 0, 3, 12], log)
    print("always_called", c, log)
    log = []
    c = first_operand([-1, 0, 3, 12], log)
    print("first_operand", c, log)
    print("nested_if_guard", nested_if_guard(4, [[1, 3], [0, 2], [1, 3], [0, 2]]))
    print("nested_if_guard", nested_if_guard(3, [[1, 2], [0, 2], [0, 1]]))


if __name__ == "__main__":
    main()
