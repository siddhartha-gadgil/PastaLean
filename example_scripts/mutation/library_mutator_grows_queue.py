"""A BFS/priority queue GROWN by a library mutator inside the loop that iterates it. Python re-reads
the list each step, so `heapq.heappush(q, …)` and `bisect.insort(xs, …)` extend the iteration exactly
as `q.append(…)` would; a snapshot `for` would stop at the initial element."""

import bisect
import heapq


def heap_walk(limit: int) -> list[int]:
    q = [1]
    for x in q:
        if x < limit:
            heapq.heappush(q, x + 1)
    return q


def insort_walk(limit: int) -> list[int]:
    xs = [10]
    for v in xs:
        if v < limit:
            bisect.insort(xs, v + 10)
    return xs


def bare_heap_walk(limit: int) -> int:
    from heapq import heappush

    q = [2]
    seen = 0
    for x in q:
        seen += 1
        if x < limit:
            heappush(q, x * 2)
    return seen


def main():
    print(heap_walk(5))        # [1, 2, 3, 4, 5]
    print(insort_walk(40))     # [10, 20, 30, 40]
    print(bare_heap_walk(16))  # 4


if __name__ == "__main__":
    main()
