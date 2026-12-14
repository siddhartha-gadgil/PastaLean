# A dict display held under an Any annotation keeps its pairs, in insertion order.
from typing import Any


def render(n: int) -> str:
    parts: list[str] = []
    d: Any = {"zebra": n, "apple": n + 1, "mango": n + 2, "kiwi": n + 3, "banana": n + 4, "cherry": n + 5}
    for k in d:
        parts.append(str(k) + "=" + str(d[k]))
    return ",".join(parts)


def main():
    for n in range(6):
        print(n, render(n))


if __name__ == "__main__":
    main()
