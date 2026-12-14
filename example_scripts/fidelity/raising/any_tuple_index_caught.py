# A boxed tuple indexed inside a try reads its element, as in CPython; past its end it raises IndexError.
from typing import Any, Tuple


def nth(q: Any, i: int) -> Any:
    return q[i]


def main():
    pair: Tuple[int, int] = (1, 2)
    for i in [0, 1, -1, 2]:
        try:
            print(i, nth(pair, i))
        except IndexError:
            print(i, "IndexError")
        except TypeError:
            print(i, "TypeError")


if __name__ == "__main__":
    main()
