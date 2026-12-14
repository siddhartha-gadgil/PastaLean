# The contract markers come from `contracts`; `check_add_tag` is never called.
from contracts import *

from audit import add_tag


def run_add_tag(log: list[str], tag: str) -> int:
    work: list[str] = log[:]
    return add_tag(work, tag)


def check_add_tag(log: list[str], tag: str) -> int:
    Ensures(Result() >= 1)
    work: list[str] = log[:]
    return add_tag(work, tag)


def main():
    rows = [[], ["x"], ["p", "q"], [""]]
    for i in range(len(rows)):
        log = rows[i]
        n = run_add_tag(log, "t")
        print(i, n, len(log))


if __name__ == "__main__":
    main()
