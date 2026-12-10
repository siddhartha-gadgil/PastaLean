# The builtin str passed as a value, to a function that applies it to each element.
from typing import Callable


def convert_all(xs: list[str], conv: Callable[[str], str]) -> list[str]:
    return [conv(x) for x in xs]


def main():
    rows = [["a", "bb"], [], ["x/y", "", "z"], ["q"], ["m", "n", "o"], ["1", "22", "333"], [" "], ["end"]]
    for i in range(len(rows)):
        print(i, len(convert_all(rows[i], str)), convert_all(rows[i], str) == rows[i])


if __name__ == "__main__":
    main()
