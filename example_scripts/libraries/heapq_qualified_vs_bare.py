"""`heapq.heappush(h, x)` and a bare imported `heappush(h, x)` must teach `h` the same element type.

The qualified form reaches inference as a module-qualified member, not as a method on a receiver
named `heapq`, so both spellings widen the empty `h = []` identically.
"""
import heapq
from heapq import heappush, heappop


def qualified():
    h = []
    for v in [5, 1, 3]:
        heapq.heappush(h, v)
    print(heapq.heappop(h))
    print(h)


def bare():
    h = []
    for v in [5, 1, 3]:
        heappush(h, v)
    print(heappop(h))
    print(h)


def main():
    qualified()
    bare()


if __name__ == "__main__":
    main()
