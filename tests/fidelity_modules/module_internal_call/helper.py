# A module whose function calls another function of the same module.
def inner(n: int) -> int:
    return n + 1


def outer(n: int) -> int:
    return inner(n) * 2
