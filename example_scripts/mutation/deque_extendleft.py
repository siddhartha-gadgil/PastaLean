"""`extendleft` is an in-place mutator that only one of the nine name lists used to carry, so it
reached codegen with no receiver rebuild and failed to elaborate."""

from collections import deque


def main():
    d = deque([3, 4])
    d.extendleft([2, 1])
    d.appendleft(0)
    print(list(d))


if __name__ == "__main__":
    main()
