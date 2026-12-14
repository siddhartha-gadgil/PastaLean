# A float operand makes the ZeroDivisionError message name the float operation, as CPython's does.
from typing import List


def ratio(a: float, b: float) -> str:
    try:
        q = a / b
    except ZeroDivisionError as err:
        return str(err)
    return str(q)


def int_ratio(a: int, b: int) -> str:
    try:
        q = a / b
    except ZeroDivisionError as err:
        return str(err)
    return str(q)


def main():
    tops: List[float] = [1.0, 1.0, -2.5, 3.0]
    bottoms: List[float] = [4.0, 0.0, 0.0, 2.0]
    for k in range(len(tops)):
        print(k, ratio(tops[k], bottoms[k]))
    nums: List[int] = [7, 7, 0]
    dens: List[int] = [2, 0, 0]
    for k in range(len(nums)):
        print(k, int_ratio(nums[k], dens[k]))


if __name__ == "__main__":
    main()
