# A Callable parameter named max is called by that name, so the call runs the function the caller passed in.
from typing import Callable


def lower_of(a: int, b: int) -> int:
    if a < b:
        return a
    return b


def pick(max: Callable[[int, int], int], a: int, b: int) -> int:
    return max(a, b)


def main():
    left = [1, 5, 9, -2, 0, 7, 7, 100]
    right = [2, 3, 9, -8, 4, 1, 8, 99]
    for i in range(len(left)):
        print(i, pick(lower_of, left[i], right[i]))


if __name__ == "__main__":
    main()
