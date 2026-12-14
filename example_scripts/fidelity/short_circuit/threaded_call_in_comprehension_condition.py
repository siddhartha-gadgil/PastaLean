# The appending function in a later operand of a list comprehension's condition: it runs once per item that reaches
# that operand, in order.
from typing import List


def record(log: List[int], x: int) -> bool:
    log.append(x)
    return x % 2 == 0


def keep_and(vs: List[int], log: List[int]) -> List[int]:
    return [v for v in vs if v > 0 and record(log, v)]


def keep_or(vs: List[int], log: List[int]) -> List[int]:
    return [v * 10 for v in vs if v < 0 or record(log, v)]


def main():
    log: List[int] = []
    kept = keep_and([-1, 0, 3, 12], log)
    print("keep_and", kept, log)
    log = []
    kept = keep_or([-1, 0, 3, 12], log)
    print("keep_or", kept, log)


if __name__ == "__main__":
    main()
