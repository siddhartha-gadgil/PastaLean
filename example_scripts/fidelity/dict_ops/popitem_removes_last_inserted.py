# `d.popitem()` removes and returns the most recently inserted pair.
from typing import Dict


def main():
    d: Dict[str, int] = {"a": 1, "b": 2, "c": 3}
    k, v = d.popitem()
    print(k)
    print(v)
    print(d)
    d["z"] = 26
    pair = d.popitem()
    print(pair)
    d.popitem()
    print(d)
    print(len(d))


if __name__ == "__main__":
    main()
