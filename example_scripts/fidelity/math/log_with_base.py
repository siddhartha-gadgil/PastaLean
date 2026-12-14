# math.log with a base argument: entropy sums, int and float bases, and int arguments.
import math
from typing import List


def entropy(ps: List[float]) -> float:
    e = 0.0
    for p in ps:
        if p > 0:
            e = e - p * math.log(p, 2)
    return e


def entropy_in_base(ps: List[float], base: int) -> float:
    e = 0.0
    for p in ps:
        if p > 0:
            e = e - p * math.log(p, base)
    return e


def log_ten(x: float) -> float:
    return math.log(x, 10)


def log_two(x: float) -> float:
    return math.log(x, 2.0)


def log_int(x: int, b: int) -> float:
    return math.log(x, b)


def main():
    ps: List[float] = [0.5, 0.25, 0.25]
    print(entropy(ps))
    print(entropy_in_base(ps, 2))
    print(entropy_in_base(ps, 4))
    for x in [1000.0, 100.0, 1.0, 0.5]:
        print(x, log_ten(x))
    for x in [8.0, 0.25, 1.0]:
        print(x, log_two(x))
    xs: List[int] = [8, 1024, 1, 81]
    bs: List[int] = [2, 2, 3, 3]
    for i in range(len(xs)):
        print(xs[i], bs[i], log_int(xs[i], bs[i]))


if __name__ == "__main__":
    main()
