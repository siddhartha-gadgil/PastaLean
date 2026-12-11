# A local annotated Optional[Dict[str, Any]] that holds a dict of ints is used as that dict.
from typing import Any, Dict, Optional


def total(m: Dict[str, int]) -> int:
    return m["a"] + m["b"]


def main():
    for n in range(3):
        r: Optional[Dict[str, Any]] = {"a": n, "b": n + 1}
        print(n, len(r), "a" in r, "z" in r, total(r))


if __name__ == "__main__":
    main()
