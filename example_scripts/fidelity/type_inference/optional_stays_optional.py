# Optional values that are only tested against None stay Optional: a guarded length and a None-initialized local.
from typing import Optional


def tail_len(x: Optional[str]) -> int:
    if x is not None:
        return len(x)
    return -1


def pick_label(n: int) -> str:
    found = None
    if n > 0:
        found = "yes"
    return found if found is not None else "no"


def main():
    print(tail_len(None))
    print(tail_len("abc"))
    print(pick_label(3))
    print(pick_label(0))


if __name__ == "__main__":
    main()
