# A heap passed to a function that pushes to it and pops from it: the caller sees the changes, for a
# nested def that reads a bound from the enclosing function and for top-level functions.
from typing import List
from heapq import *


def k_smallest(nums: List[int], k: int) -> List[int]:
    def push(pq: List[int], x: int) -> None:
        heappush(pq, -x)
        if len(pq) > k:
            heappop(pq)

    heap: List[int] = []
    for v in nums:
        push(heap, v)
    return sorted(-x for x in heap)


def add_all(h: List[int], xs: List[int]) -> None:
    for x in xs:
        heappush(h, x)


def pop_two(h: List[int]) -> int:
    a = heappop(h)
    b = heappop(h)
    return a + b


def main():
    print(k_smallest([5, 1, 9, 3, 7, 2], 3))
    print(k_smallest([4, 4, 1, 8], 2))
    print(k_smallest([6], 2))
    h: List[int] = []
    add_all(h, [8, 3, 5, 1])
    print(h)
    total = pop_two(h)
    print(total, h)
    add_all(h, [0, 9])
    print(h)


if __name__ == "__main__":
    main()
