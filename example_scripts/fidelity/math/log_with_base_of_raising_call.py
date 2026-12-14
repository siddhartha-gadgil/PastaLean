# math.log with a base argument whose first argument is a call that can raise.
import math


def checked(x: float) -> float:
    if x <= 0.0:
        raise ValueError("not positive")
    return x


def bits(x: float) -> float:
    return math.log(checked(x), 2)


def main():
    for x in [8.0, 0.25, 1.0]:
        print(x, bits(x))


if __name__ == "__main__":
    main()
