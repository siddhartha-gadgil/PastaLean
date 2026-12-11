# `{**c}` spreads a Counter or a defaultdict into a dict display, in insertion order.
from collections import Counter, defaultdict
from typing import Dict


def main():
    c = Counter("abca")
    d: Dict[str, int] = {**c, "z": 9}
    print(d)
    dd = defaultdict(int)
    dd["k"] += 2
    e: Dict[str, int] = {"first": 1, **dd}
    print(e)


if __name__ == "__main__":
    main()
