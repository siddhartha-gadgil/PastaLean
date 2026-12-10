# A variadic tuple of pairs is a sequence of pairs, each unpacked by a loop target.
from typing import Tuple


def count_pairs(x: Tuple[Tuple[str, str], ...]) -> int:
    total = 0
    items = 0
    for k, v in x:
        total += len(k)
        items += 1
    return total * 10 + items


def count_default(x: Tuple[Tuple[str, str], ...] = (("url", "u"),)) -> int:
    total = 0
    items = 0
    for k, v in x:
        total += len(k)
        items += 1
    return total * 10 + items


def main():
    print(count_pairs((("ab", "c"), ("de", "f"))))
    print(count_pairs((("ab", "c"),)))
    print(count_default())


if __name__ == "__main__":
    main()
