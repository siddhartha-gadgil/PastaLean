# A function that no handler reaches keeps its plain operations in a module that has a try.
from typing import Dict, List


def ratio(a: int, b: int) -> int:
    return a // b


def safe_ratio(a: int, b: int) -> int:
    try:
        return ratio(a, b)
    except ZeroDivisionError:
        return 0


def mix(xs: List[int], d: Dict[str, int], n: int) -> int:
    return xs[n % 3] + d["a"] + n // 4


def main():
    xs: List[int] = [10, 20, 30]
    d: Dict[str, int] = {"a": 5}
    total = 0
    for n in [3, 7, 8, -5]:
        total += mix(xs, d, n)
    print(total, safe_ratio(100, 4))


if __name__ == "__main__":
    main()
