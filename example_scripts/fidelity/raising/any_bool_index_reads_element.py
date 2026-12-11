# A boxed list or string indexed by a bool reads element 0 or 1, as in CPython.
from typing import Any, List


def nth(q: Any, flag: bool) -> Any:
    return q[flag]


def main():
    words: List[str] = ["no", "yes"]
    for flag in [False, True]:
        try:
            print(flag, nth(words, flag), nth("ab", flag))
        except TypeError:
            print(flag, "TypeError")


if __name__ == "__main__":
    main()
