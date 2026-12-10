# A contract wrapper over a function that appends to its list parameter (--heap). Under reference
# semantics the wrapper takes the list by reference like its callee, so it passes the list on as is.
# `run_add_tag` is `check_add_tag` without its contract line; the main block calls it.
from contracts import *


def add_tag(log: list[str], tag: str) -> int:
    log.append(tag)
    return len(log)


def run_add_tag(log: list[str], tag: str) -> int:
    return add_tag(log, tag)


def check_add_tag(log: list[str], tag: str) -> int:
    Ensures(Result() >= 1)
    return add_tag(log, tag)


if __name__ == "__main__":
    a = ["x"]
    na = run_add_tag(a, "t")
    print(0, na, len(a))  # 0 2 2
    b = ["p", "q"]
    nb = run_add_tag(b, "t")
    print(1, nb, len(b))  # 1 3 3
    c = [""]
    nc = run_add_tag(c, "t")
    print(2, nc, len(c))  # 2 2 2
