# The builtin int passed as a value, to a function that applies it to each element.
from typing import Callable


def parse_all(xs: list[str], conv: Callable[[str], int]) -> int:
    total = 0
    for x in xs:
        total = total + conv(x)
    return total


def main():
    rows = [["1", "2"], [], ["10", "20", "30"], ["7"], ["0", "0"], ["100", "5"], ["42"], ["3", "4", "5", "6"]]
    for i in range(len(rows)):
        print(i, parse_all(rows[i], int))


if __name__ == "__main__":
    main()
