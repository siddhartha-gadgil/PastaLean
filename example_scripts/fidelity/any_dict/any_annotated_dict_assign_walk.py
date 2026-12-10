# An Any-annotated empty dict filled by item assignment keeps insertion order.
from typing import Any


def render(n: int) -> str:
    parts: list[str] = []
    d: Any = {}
    for k in ["zebra", "apple", "mango", "kiwi", "banana", "cherry"]:
        d[k] = n + len(k)
    for k in d:
        parts.append(str(k) + "=" + str(d[k]))
    return ",".join(parts)


def main():
    for n in range(6):
        print(n, render(n))


if __name__ == "__main__":
    main()
