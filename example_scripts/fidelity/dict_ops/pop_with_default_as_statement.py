# A `d.pop(key, default)` statement removes the key, whatever the default is.
from typing import Dict


def drop(d: Dict[str, int], k: str) -> None:
    d.pop(k, None)


def main():
    d: Dict[str, int] = {"a": 1, "b": 2, "c": 3}
    d.pop("a", None)
    print(len(d))
    print("a" in d)
    d.pop("zz", None)
    print(len(d))
    d.pop("b", 0)
    print(sorted(d))
    drop(d, "c")
    print(len(d))
    print(d)


if __name__ == "__main__":
    main()
