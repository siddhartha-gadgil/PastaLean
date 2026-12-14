# A contract wrapper copies its list parameter, appends to the copy, and returns the copy; one Ensures conjoins a clause
# on the parameter with a clause on the result.
# `tagged_copy` is `check_tagged_copy` without its contract lines; `main` calls it.
from contracts import *


def add_tag(work: list[str], tag: str) -> None:
    work.append(tag)


def tagged_copy(p: list[str], tag: str) -> list[str]:
    work: list[str] = p[:]
    add_tag(work, tag)
    return work


def check_tagged_copy(p: list[str], tag: str) -> list[str]:
    Requires(len(p) == 2)
    Ensures(len(p) == 2 and len(Result()) == len(p) + 1)
    work: list[str] = p[:]
    add_tag(work, tag)
    return work


def main():
    for i in range(4):
        p: list[str] = []
        p.append("a")
        p.append("b" + str(i))
        res = tagged_copy(p, "t" + str(i))
        print(i, len(p), len(res))


if __name__ == "__main__":
    main()
