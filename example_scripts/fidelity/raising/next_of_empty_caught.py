# next() of an empty iterator raises StopIteration, so the handler must run.
from typing import List


def first_word(words: List[str]) -> str:
    try:
        return next(iter(words))
    except StopIteration:
        return "none"


def main():
    print(first_word(["alpha", "beta"]))
    print(first_word([]))


if __name__ == "__main__":
    main()
