# A star import of a local module brings in its public constants.
from limits import *


def capped(n: int) -> int:
    if n > LIMIT:
        return LIMIT
    return n


def tag(name: str) -> str:
    for p in PREFIXES:
        if name.startswith(p):
            return p
    return "none"


def main():
    values = [5, 100, 101, 0, -3, 250]
    names = ["pre-alpha", "sub-zero", "x-ray", "other", "", "pre-"]
    for i in range(len(values)):
        print(i, capped(values[i]), tag(names[i]))


if __name__ == "__main__":
    main()
