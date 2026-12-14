# heapq on floats: the layout heapify leaves and the order heappop returns, and a sum taken while
# popping, where the total starts as the int 0 and becomes a float.
from typing import List
from heapq import heapify, heappop, heappush


def heap_float_sum(vals: List[int]) -> float:
    h: List[float] = []
    for v in vals:
        heappush(h, v / 2)
    acc = 0
    while h:
        acc = acc + heappop(h)
    return acc


def main():
    print(heap_float_sum([4, 2, 8, 6]))
    print(heap_float_sum([7, -3, 1]))
    print(heap_float_sum([3, 5]))
    xs = [2.5, -0.75, 10.0, -0.75, 0.5]
    heapify(xs)
    for x in xs:
        print(x)
    print("--")
    while xs:
        print(heappop(xs))


if __name__ == "__main__":
    main()
