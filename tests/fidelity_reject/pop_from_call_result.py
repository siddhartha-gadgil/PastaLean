# `pop` on a dict that a call returned is refused: the removal cannot be stored back.
from typing import Dict


def make() -> Dict[str, int]:
    return {"a": 1, "b": 2}


def main():
    v = make().pop("a")
    print(v)


if __name__ == "__main__":
    main()
