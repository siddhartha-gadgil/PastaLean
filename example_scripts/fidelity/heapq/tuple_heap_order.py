# heapq on tuples: tuples compare item by item, so tuples with equal first items are ordered by the
# second one, and a (distance, node) heap gives the nodes back in distance order.
from typing import List, Tuple
from heapq import heapify, heappop, heappush


def show_pairs(h: List[Tuple[int, int]]) -> None:
    for a, b in h:
        print(a, b)


def drain_pairs(values: List[Tuple[int, int]]) -> None:
    h = list(values)
    while h:
        a, b = heappop(h)
        print(a, b)


def show_tagged(h: List[Tuple[int, str]]) -> None:
    for p, s in h:
        print(p, s)


def drain_tagged(values: List[Tuple[int, str]]) -> None:
    h = list(values)
    while h:
        p, s = heappop(h)
        print(p, s)


def visit_order(edges: List[Tuple[int, int]]) -> List[int]:
    pq: List[Tuple[int, int]] = []
    for dist, node in edges:
        heappush(pq, (dist, node))
    order: List[int] = []
    while pq:
        d, n = heappop(pq)
        order.append(n)
    return order


def float_visit_order(edges: List[Tuple[float, int]]) -> List[int]:
    pq: List[Tuple[float, int]] = []
    for dist, node in edges:
        heappush(pq, (dist, node))
    order: List[int] = []
    while pq:
        d, n = heappop(pq)
        order.append(n)
    return order


def main():
    pairs = [(5, 1), (2, 9), (10, 0), (2, 3)]
    heapify(pairs)
    show_pairs(pairs)
    print("--")
    drain_pairs(pairs)
    print("--")
    tagged = [(10, "c"), (2, "a"), (1, "z"), (1, "a"), (2, "b")]
    heapify(tagged)
    show_tagged(tagged)
    print("--")
    drain_tagged(tagged)
    print("--")
    print(visit_order([(12, 4), (7, 2), (100, 1), (7, 0), (9, 3)]))
    print(visit_order([(3, 1), (3, 0), (1, 2)]))
    print(float_visit_order([(1.5, 3), (0.5, 1), (1.5, 0), (0.25, 2)]))


if __name__ == "__main__":
    main()
