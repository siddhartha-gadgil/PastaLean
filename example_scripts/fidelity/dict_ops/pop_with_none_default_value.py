# `d.pop(key, None)` yields None for a missing key, and `d.pop(key, default)` yields the default.
from typing import Dict, Optional


def main():
    d: Dict[str, int] = {"a": 1, "b": 2}
    x: Optional[int] = d.pop("a", None)
    y: Optional[int] = d.pop("zz", None)
    print(x)
    print(y)
    print(len(d))
    z = d.pop("b", 7)
    w = d.pop("b", 7)
    print(z)
    print(w)
    print(len(d))


if __name__ == "__main__":
    main()
