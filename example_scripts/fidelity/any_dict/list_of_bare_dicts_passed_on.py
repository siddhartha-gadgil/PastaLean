# A parameter annotated as a list of bare dicts and passed on takes its type from the callee.
from typing import Dict, List


def inner(xs: List[Dict[str, int]]) -> int:
    return len(xs)


def outer(xs: List[dict]) -> int:
    return inner(xs)


def main():
    print(outer([{"a": 1}]), outer([{"a": 1}, {"b": 2}]), outer([]))


if __name__ == "__main__":
    main()
