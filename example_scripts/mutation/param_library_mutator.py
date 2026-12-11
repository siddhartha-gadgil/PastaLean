"""A top-level function that mutates a list PARAMETER through a library mutator: the parameter has
to be threaded back on the return, exactly as a direct `h.append(x)` is."""

import heapq


def bump(h, x):
    heapq.heappush(h, x)


def main():
    pq = []
    bump(pq, 3)
    bump(pq, 1)
    print(pq)


if __name__ == "__main__":
    main()
