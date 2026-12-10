# A contract wrapper calls a function that looks a key up with dict.get and a default, so nothing raises.
from contracts import *

_LEVELS = {"LOW": 1, "HIGH": 3}


def level_or_zero(name: str) -> int:
    return _LEVELS.get(name, 0)


def check_level_or_zero(name: str) -> int:
    Ensures(Result() >= 0 and Result() <= 3)
    return level_or_zero(name)


def main():
    names = ["LOW", "HIGH", "MEDIUM", "", "low", "HIGH", "LOW", "x"]
    for i in range(len(names)):
        print(i, level_or_zero(names[i]))


if __name__ == "__main__":
    main()
