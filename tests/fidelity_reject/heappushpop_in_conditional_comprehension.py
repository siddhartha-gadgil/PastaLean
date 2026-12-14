# heappushpop returns a value and changes the heap. In a comprehension that is itself under a
# condition it cannot be opened into a loop, so the translation stops with the message for
# state-changing comprehension elements.
from typing import List
from heapq import heapify, heappushpop


def main():
    h = [4, 1, 7]
    heapify(h)
    vals = [3, -2, 9]
    kept = [heappushpop(h, v) for v in vals] if len(vals) > 0 else []
    print(kept, h)


if __name__ == "__main__":
    main()
