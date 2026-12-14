# A KeyError counter and an IndexError read inside str() print what CPython prints.
from typing import Dict, List


def bumped(word: str) -> int:
    counts: Dict[str, int] = {"a": 2, "b": 5}
    try:
        counts[word] += 1
    except KeyError:
        counts[word] = 1
    return counts[word]


def label(xs: List[str], i: int) -> str:
    try:
        return str(xs[i])
    except IndexError:
        return ""


def main():
    for w in ["a", "zz", "b"]:
        print(w, bumped(w))
    xs: List[str] = ["x", "y"]
    for i in [0, 1, 2, -1, -3]:
        print(i, "[" + label(xs, i) + "]")


if __name__ == "__main__":
    main()
