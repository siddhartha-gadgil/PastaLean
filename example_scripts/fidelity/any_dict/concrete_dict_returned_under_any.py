# A function annotated Dict[str, Any] whose returns are all dicts of ints returns the dict it builds.
from typing import Any, Dict


def build(n: int) -> Dict[str, Any]:
    d = {"a": n, "b": n + 1}
    return d


def build_display(n: int) -> Dict[str, Any]:
    return {"a": n, "b": n + 1}


def build_loop(n: int) -> Dict[str, Any]:
    d = {"a": 1, "b": 0}
    for i in range(n):
        d["a"] += i
        d["b"] += i
    return d


def total(m: Dict[str, int]) -> int:
    return m["a"] + m["b"]


def main():
    for n in range(4):
        x: int = build(n)["a"]
        print(n, x, build(n).get("b", 0), total(build(n)), total(build_display(n)), total(build_loop(n)))


if __name__ == "__main__":
    main()
