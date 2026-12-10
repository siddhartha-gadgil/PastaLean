# A contract wrapper that copies its list parameter before the functions it calls append to the list.
from contracts import *


def add_tag(log: list[str], tag: str) -> int:
    log.append(tag)
    return len(log)


def tag_twice(log: list[str]) -> list[str]:
    return (add_tag(log, "a"), add_tag(log, "b"), log)[2]


def check_tag_twice(log: list[str]) -> list[str]:
    Ensures(len(Result()) >= 2)
    work: list[str] = log[:]
    return tag_twice(work)


def main():
    rows = [[], ["x"], ["p", "q"], [""]]
    for i in range(len(rows)):
        log = rows[i]
        out = tag_twice(log)
        print(i, len(out), out[len(out) - 1], len(log))


if __name__ == "__main__":
    main()
