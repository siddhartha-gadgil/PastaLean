# The builtin len passed as a value, to a function that applies it to each element.
from typing import Callable


def measure_all(xs: list[str], measure: Callable[[str], int]) -> int:
    total = 0
    for x in xs:
        total = total + measure(x)
    return total


def main():
    rows = [["a", "bb"], [], ["x/y", "", "z"], ["q"], ["m", "n", "o"], ["1", "22", "333"], [" "], ["end"]]
    for i in range(len(rows)):
        print(i, measure_all(rows[i], len))


if __name__ == "__main__":
    main()
