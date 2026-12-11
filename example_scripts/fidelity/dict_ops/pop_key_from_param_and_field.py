# `pop(key)` removes a key from a dict held in a parameter or a field; list pops are unchanged.
from typing import Dict, List


class Registry:
    def __init__(self) -> None:
        self.items: Dict[str, int] = {"a": 1, "b": 2, "c": 3}

    def take(self, k: str) -> int:
        return self.items.pop(k)

    def discard(self, k: str) -> None:
        self.items.pop(k)


def take_from(d: Dict[str, int], k: str) -> int:
    v = d.pop(k)
    return v


def drop_from(d: Dict[str, int], k: str) -> None:
    d.pop(k)


def main():
    r = Registry()
    first = r.take("a")
    print(first)
    print(len(r.items))
    r.discard("b")
    print(r.items)
    d: Dict[str, int] = {"x": 7, "y": 8, "z": 9}
    got = take_from(d, "x")
    print(got)
    drop_from(d, "y")
    print(d)
    xs: List[int] = [5, 6, 7]
    head = xs.pop(0)
    print(head)
    print(xs)
    last = xs.pop()
    print(last)
    print(xs)


if __name__ == "__main__":
    main()
