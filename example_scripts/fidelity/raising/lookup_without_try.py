# List and dict reads that succeed, with no handler anywhere.
from typing import Dict, List


def pick(xs: List[int], d: Dict[str, int]) -> int:
    return xs[1] + d["a"]


def main():
    print(pick([10, 20, 30], {"a": 5}))


if __name__ == "__main__":
    main()
