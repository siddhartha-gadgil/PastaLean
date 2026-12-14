# heapq on a list of ints: the layout heappush and heapify leave, the order heappop returns, and the
# value and the heap that heappushpop and heapreplace give back.
from typing import List
from heapq import heapify, heappop, heappush, heappushpop, heapreplace


def pushed(values: List[int]) -> List[int]:
    h: List[int] = []
    for v in values:
        heappush(h, v)
    return h


def heapified(values: List[int]) -> List[int]:
    h = list(values)
    heapify(h)
    return h


def drained(values: List[int]) -> List[int]:
    h = list(values)
    out: List[int] = []
    while h:
        out.append(heappop(h))
    return out


def main():
    a = pushed([5, 1, 3])
    print(a)
    print(drained(a))
    b = pushed([9, 8, 7, 6, 5, 4, 3, 2, 1, 0])
    print(b)
    print(drained(b))
    c = heapified([3, -1, 12, 3, 0, -7, 3])
    print(c)
    print(drained(c))
    d = heapified([9, 8, 7, 6, 5, 4, 3, 2, 1, 0])
    print(d)
    h = [1, 3, 5]
    first = heappushpop(h, 0)
    print(first, h)
    second = heappushpop(h, 4)
    print(second, h)
    third = heapreplace(h, 2)
    print(third, h)
    e: List[int] = []
    fourth = heappushpop(e, 7)
    print(fourth, e)


if __name__ == "__main__":
    main()
