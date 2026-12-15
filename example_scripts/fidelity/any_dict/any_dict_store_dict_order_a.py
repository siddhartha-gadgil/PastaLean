# A dict display stored by key into a Dict[str, Any], and one nested in the dict's own display, print in insertion order.
from typing import Any, Dict


def main():
    d: Dict[str, Any] = {"first": {"pear": 10, "fig": 20, "lime": 30, "date": 40}, "n": 7, "s": "x"}
    d["k"] = {"zebra": 1, "apple": 2, "mango": 3, "kiwi": 4, "banana": 5}
    print(d["k"])
    print(d)


if __name__ == "__main__":
    main()
