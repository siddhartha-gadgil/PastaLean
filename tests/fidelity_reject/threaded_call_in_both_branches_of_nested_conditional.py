# A conditional expression inside a larger expression with an appending call in both branches has no value to
# start a temporary from, so the translation is refused with a pointer to the if statement form.
from typing import List


def record(log: List[int], x: int) -> bool:
    log.append(x)
    return x % 2 == 0


def as_int(b: bool) -> int:
    if b:
        return 1
    return 0


def both(x: int, log: List[int]) -> int:
    return as_int(record(log, x) if x > 0 else record(log, -x))


def main():
    log: List[int] = []
    print(both(3, log), log)


if __name__ == "__main__":
    main()
