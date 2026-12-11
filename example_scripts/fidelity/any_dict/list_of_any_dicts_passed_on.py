# A parameter annotated as a list of dicts with Any values and passed on takes its type from the callee.
from typing import Any, Dict, List


def inner(xs: List[Dict[str, int]]) -> int:
    total = 0
    for e in xs:
        total += e["a"]
    return total


def outer(xs: List[Dict[str, Any]]) -> int:
    return inner(xs)


def outer_first(xs: List[Dict[str, Any]]) -> int:
    rest = inner(xs)
    return xs[0].get("a", 0) + rest


def main():
    print(outer([{"a": 1}]), outer([{"a": 1}, {"a": 5}]), outer([]))
    print(outer_first([{"a": 2}]), outer_first([{"a": 3}, {"a": 4}]))


if __name__ == "__main__":
    main()
