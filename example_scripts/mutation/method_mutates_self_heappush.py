"""A method mutating `self.X` through a LIBRARY mutator rather than a method call: the mutated
argument is rooted at `self`, so the method mutates `self` and its caller must rebind."""

import heapq


class PQ:
    def __init__(self):
        self.h = [5]

    def push(self, v):
        heapq.heappush(self.h, v)


def main():
    p = PQ()
    p.push(1)
    p.push(3)
    print(p.h)


if __name__ == "__main__":
    main()
