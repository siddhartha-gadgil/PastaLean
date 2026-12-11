# A helper that writes into its dict argument, called inside a try, prints what CPython prints.
from typing import Dict


def remember(seen: Dict[str, int], word: str) -> int:
    seen[word] = len(word)
    return seen[word] // 2


def main():
    seen: Dict[str, int] = {}
    try:
        a = remember(seen, "apple")
        b = remember(seen, "go")
    except KeyError:
        a = -1
        b = -1
    print(a, b, len(seen))
    for w in ["apple", "go"]:
        print(w, seen[w])


if __name__ == "__main__":
    main()
