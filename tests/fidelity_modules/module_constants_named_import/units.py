# Functions, a public constant and a private constant that another file imports by name.
def add(a: int, b: int) -> int:
    return a + b


def scale(xs: list[int], factor: int) -> list[int]:
    return [x * factor for x in xs]


BASE = 40

_INTERNAL = 7
