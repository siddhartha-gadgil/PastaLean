# A star import of a module with a literal `__all__`: `max` here is still the builtin.
from picks import *


def show(xs: list[int]) -> None:
    print(max(xs), headroom(xs))


def main():
    show([3, 9, 4])
    show([5])
    show([-2, 7, 0, 7])


if __name__ == "__main__":
    main()
