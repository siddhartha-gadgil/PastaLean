# int() of a value held as Any raises for bad text and for a list, so the handler runs.
from typing import Any


def parse(x: Any) -> int:
    try:
        return int(x)
    except (TypeError, ValueError):
        return -1


def parse_or_minus_two(x: Any) -> int:
    try:
        return int(x)
    except Exception:
        return -2


def main():
    print(parse("12"), parse_or_minus_two("12"))
    print(parse(" 7 "), parse_or_minus_two(" 7 "))
    print(parse("1_0"), parse_or_minus_two("1_0"))
    print(parse("+5"), parse_or_minus_two("+5"))
    print(parse("-3"), parse_or_minus_two("-3"))
    print(parse("x"), parse_or_minus_two("x"))
    print(parse(""), parse_or_minus_two(""))
    print(parse("1.5"), parse_or_minus_two("1.5"))
    print(parse([1]), parse_or_minus_two([1]))
    print(parse(7), parse_or_minus_two(7))
    print(parse(3.7), parse_or_minus_two(3.7))
    print(parse(True), parse_or_minus_two(True))


if __name__ == "__main__":
    main()
