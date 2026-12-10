# An assert whose message calls a function that appends to a list: Python evaluates the message only when the
# assertion fails, so the call cannot run ahead of the test, and the translation is refused.
from typing import List


def record(log: List[int], x: int) -> int:
    log.append(x)
    return len(log)


def checked(x: int, log: List[int]) -> int:
    assert x >= 0, record(log, x)
    return x


def main():
    log: List[int] = []
    print(checked(3, log), log)


if __name__ == "__main__":
    main()
