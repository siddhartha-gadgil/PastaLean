# heapq.nsmallest and heapq.nlargest give the same list as sorted(iterable, key=key)[:n] and
# sorted(iterable, key=key, reverse=True)[:n]: equal elements keep their order in the input, and a
# count of zero or less gives an empty list.
from typing import List
from heapq import nlargest, nsmallest


def magnitude(v: int) -> int:
    return abs(v)


def length(w: str) -> int:
    return len(w)


def main():
    nums = [5, -2, 9, 0, -2, 7, 3]
    print(nsmallest(3, nums))
    print(nlargest(3, nums))
    print(nsmallest(0, nums), nlargest(-1, nums))
    print(nsmallest(10, nums))
    print(nlargest(1, nums), nsmallest(1, nums))
    print(nsmallest(3, nums, key=magnitude))
    print(nlargest(3, nums, key=magnitude))
    words = ["bb", "a", "ccc", "dd", "e"]
    print(" ".join(nsmallest(2, words, key=length)))
    print(" ".join(nlargest(2, words, key=length)))
    print(" ".join(nlargest(3, words)))


if __name__ == "__main__":
    main()
