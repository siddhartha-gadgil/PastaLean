# An index past either end of a list raises IndexError; negative indexes in range still work.
from typing import List


def at(i: int) -> str:
    xs: List[str] = ["p", "q", "r"]
    try:
        v = xs[i]
    except IndexError:
        v = "none"
    return v


def main():
    for i in [0, 1, 2, 3, -1, -3, -4, 5]:
        print(i, at(i))


if __name__ == "__main__":
    main()
