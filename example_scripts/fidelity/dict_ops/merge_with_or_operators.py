# `a | b` and `a |= b` merge dicts: left keys keep their positions and the right values win.
from typing import Dict


def main():
    a: Dict[str, int] = {"x": 1, "y": 2}
    b: Dict[str, int] = {"y": 20, "z": 30}
    c = a | b
    print(c)
    print(a)
    a |= {"w": 4, "x": 10}
    print(a)
    print(b | a)


if __name__ == "__main__":
    main()
