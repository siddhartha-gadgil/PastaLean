# int() of a value held as Any, with no handler anywhere, keeps reading valid input.
from typing import Any


def bump(x: Any) -> int:
    return int(x) + 1


def main():
    print(bump("41"))
    print(bump(" 7 "))
    print(bump("1_0"))
    print(bump(7))
    print(bump(3.7))
    print(bump(True))


if __name__ == "__main__":
    main()
