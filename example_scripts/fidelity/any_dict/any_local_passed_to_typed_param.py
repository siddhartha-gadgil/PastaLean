# A local annotated Any that holds a dict of ints is passed to a parameter typed as that dict.
from typing import Any, Dict


def total(m: Dict[str, int]) -> int:
    return m["a"] + m["b"]


def make_total(n: int) -> int:
    d: Any = {"a": n, "b": n + 1}
    return total(d)


def main():
    print(make_total(0), make_total(1), make_total(2))


if __name__ == "__main__":
    main()
