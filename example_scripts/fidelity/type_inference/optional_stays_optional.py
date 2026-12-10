# An Optional parameter that is only tested against None stays Optional: a length read under the guard.
from typing import Optional


def tail_len(x: Optional[str]) -> int:
    if x is not None:
        return len(x)
    return -1


def main():
    print(tail_len(None))
    print(tail_len("abc"))


if __name__ == "__main__":
    main()
