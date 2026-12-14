# A star import of a local module brings in its public functions.
from tagger import *


def run_add_tag(log: list[str], tag: str) -> int:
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
