# `dict.fromkeys(keys, value)` maps each distinct key, in first-seen order, to one value.
from typing import Dict, List


def main():
    names: List[str] = ["b", "a", "b", "c"]
    d = dict.fromkeys(names)
    print(d)
    e: Dict[str, int] = dict.fromkeys(names, 0)
    e["a"] = 5
    print(e)
    print(len(dict.fromkeys("hello")))


if __name__ == "__main__":
    main()
