# A contract wrapper calls a function that catches a ValueError raised by another function.
from contracts import *


def limited(n: int) -> int:
    if n > 100:
        raise ValueError("limit exceeded")
    return n


def safe_limited(n: int) -> int:
    try:
        return limited(n)
    except ValueError:
        return 100


def check_safe_limited(n: int) -> int:
    Ensures(Result() <= 100)
    return safe_limited(n)


def main():
    values = [5, 100, 101, 0, -3, 1000, 99, 150]
    for i in range(len(values)):
        print(i, safe_limited(values[i]))


if __name__ == "__main__":
    main()
