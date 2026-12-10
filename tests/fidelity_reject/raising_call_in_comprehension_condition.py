# A list comprehension whose condition calls a function that can raise: the condition would have to run as an
# action for each item, which the comprehension's filter cannot do, so the translation is refused.
from typing import List


def check(x: int) -> bool:
    if x < 0:
        raise ValueError("negative")
    return x % 2 == 0


def keep(vs: List[int]) -> List[int]:
    return [v for v in vs if v >= 0 and check(v)]


def main():
    print(keep([0, 3, 12]))


if __name__ == "__main__":
    main()
