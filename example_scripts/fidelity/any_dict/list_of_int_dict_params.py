# A parameter annotated as a list of dicts with int values keeps its type.
from typing import Dict, List


def count_key(xs: List[Dict[str, int]], k: str) -> int:
    n = 0
    for e in xs:
        if k in e:
            n += 1
    return n


def main():
    rows: List[Dict[str, int]] = [{"key": 1}, {"value": 2}, {"key": 3, "value": 4}]
    for k in ["key", "value", "zz"]:
        print(k, count_key(rows, k))


if __name__ == "__main__":
    main()
