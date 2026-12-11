"""A library mutator captured by a closure must thread back in BOTH spellings — qualified
(`heapq.heappush`) and bare (`from bisect import insort`) — and for every library that declares a
mutator, not just heapq."""

import heapq
from bisect import insort


def main():
    pq = [3]

    def push(v):
        heapq.heappush(pq, v)

    xs = [1, 3, 5]

    def put(v):
        insort(xs, v)

    push(1)
    push(2)
    put(4)
    put(2)
    print(pq)
    print(xs)


if __name__ == "__main__":
    main()
