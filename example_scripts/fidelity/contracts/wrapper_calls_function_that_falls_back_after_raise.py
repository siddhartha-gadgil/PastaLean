# A contract wrapper calls a function that catches a ValueError and falls back to 0.
from contracts import *

_LEVELS = {"LOW": 1, "HIGH": 3}


def level_of(name: str) -> int:
    if name not in _LEVELS:
        raise ValueError("unknown level")
    return _LEVELS[name]


def level_or_zero(name: str) -> int:
    try:
        return level_of(name)
    except ValueError:
        return 0


def check_level_or_zero(name: str) -> int:
    Ensures(Result() >= 0 and Result() <= 3)
    return level_or_zero(name)


def main():
    names = ["LOW", "HIGH", "MEDIUM", "", "low", "HIGH", "LOW", "x"]
    for i in range(len(names)):
        print(i, level_or_zero(names[i]))


if __name__ == "__main__":
    main()
