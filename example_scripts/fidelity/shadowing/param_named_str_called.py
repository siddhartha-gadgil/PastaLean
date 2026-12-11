# A Callable parameter named str is called by that name, so the call runs the function the caller passed in.
from typing import Callable


def hash_text(n: int) -> str:
    return "#" + str(n)


def apply_conv(str: Callable[[int], str], n: int) -> str:
    return str(n)


def tag(s: str) -> str:
    return "<" + s + ">"


def tag_each(str: Callable[[str], str], xs: list[str]) -> list[str]:
    return [str(x) for x in xs]


def main():
    values = [0, 5, 10, 11, 100, -3, 12, 7]
    for i in range(len(values)):
        print(i, apply_conv(hash_text, values[i]))
    print(tag_each(tag, ["a", "bb", ""]))
    print(tag_each(tag, ["x"]))


if __name__ == "__main__":
    main()
