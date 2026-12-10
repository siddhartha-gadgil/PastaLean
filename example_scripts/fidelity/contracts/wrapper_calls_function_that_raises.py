# A contract wrapper calls a function that raises ValueError, and Requires excludes every input that raises.
from contracts import *

_LEVELS = {"LOW": 1, "HIGH": 3}


def level_of(name: str) -> int:
    if name not in _LEVELS:
        raise ValueError("unknown level")
    return _LEVELS[name]


def check_level_of(name: str) -> int:
    Requires(name in _LEVELS)
    Ensures(Result() >= 1)
    return level_of(name)


def main():
    names = ["LOW", "HIGH", "MEDIUM", "", "low", "HIGH", "LOW", "x"]
    for i in range(len(names)):
        try:
            print(i, level_of(names[i]))
        except ValueError:
            print(i, "error")


if __name__ == "__main__":
    main()
