# heapq on strings: strings compare by code point, so the empty string comes first and uppercase
# letters come before lowercase ones.
from typing import List
from heapq import heapify, heappop, heappush


def drained(values: List[str]) -> List[str]:
    h = list(values)
    out: List[str] = []
    while h:
        out.append(heappop(h))
    return out


def main():
    fruit = ["pear", "apple", "fig", "date", "cherry"]
    heapify(fruit)
    print(" ".join(fruit))
    heappush(fruit, "banana")
    print(" ".join(fruit))
    print(" ".join(drained(fruit)))
    words = ["b", "ab", "a", "B", "", "aa"]
    heapify(words)
    print("|".join(words))
    print("|".join(drained(words)))


if __name__ == "__main__":
    main()
