# dict.get on concrete value types: a stored 0 is present, an absent key is None, defaults still apply.
from typing import Dict


def is_missing(d: Dict[str, int], k: str) -> int:
    if d.get(k) is None:
        return 1
    return 0


def total(d: Dict[str, int], k: str) -> int:
    return d.get(k, 0) + 1


def main():
    d: Dict[str, int] = {"a": 5, "b": 0}
    print(is_missing(d, "a"), is_missing(d, "b"), is_missing(d, "zz"))
    print(total(d, "a"), total(d, "b"), total(d, "zz"))
    print(d.get("a"), d.get("zz"))


if __name__ == "__main__":
    main()
