# A local annotated Any that holds a dict of ints, read with get and a default.
from typing import Any


def total_with_defaults(n: int) -> int:
    d: Any = {"a": n, "b": n + 1}
    missing: int = d.get("c", 0)
    present: int = d.get("b", 0)
    return missing + present


def main():
    print(total_with_defaults(0), total_with_defaults(1), total_with_defaults(2))


if __name__ == "__main__":
    main()
