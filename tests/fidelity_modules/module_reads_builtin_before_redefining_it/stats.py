# `LARGEST` uses the builtin `max`, before this module defines a `max` of its own.
LARGEST = max([3, 9, 4])


def max(xs: list[int]) -> int:
    return -1


def spread(xs: list[int]) -> int:
    return LARGEST - len(xs)
