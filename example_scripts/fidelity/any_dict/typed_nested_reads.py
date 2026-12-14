# Chained subscripts through a dict of dicts with a concrete value type.
from typing import Dict


def read_typed(m: Dict[str, Dict[str, int]]) -> int:
    return m["a"]["b"] + m["a"]["e"]


def main():
    for n in range(4):
        m: Dict[str, Dict[str, int]] = {"a": {"b": n, "e": 10}}
        print(n, read_typed(m))


if __name__ == "__main__":
    main()
