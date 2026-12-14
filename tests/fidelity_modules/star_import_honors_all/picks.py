# `__all__` names only `headroom`, so a star import leaves this module's own `max` out.
__all__ = ["headroom"]


def max(xs: list[int]) -> int:
    return 100


def headroom(xs: list[int]) -> int:
    return max(xs) - len(xs)
