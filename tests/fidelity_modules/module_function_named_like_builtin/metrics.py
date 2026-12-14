# A module that defines its own `sum` and calls it from another function.
def sum(xs: list[int]) -> int:
    return 100 + len(xs)


def total(xs: list[int]) -> int:
    return sum(xs) + 1
