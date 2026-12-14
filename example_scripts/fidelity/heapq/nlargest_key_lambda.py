# heapq.nlargest and heapq.nsmallest with a key lambda over (id, score) pairs: pairs with equal
# scores keep their order in the input.
from typing import List, Tuple
from heapq import nlargest, nsmallest


def ids(pairs: List[Tuple[int, int]]) -> List[int]:
    out: List[int] = []
    for i, s in pairs:
        out.append(i)
    return out


def main():
    scores = [(1, 5), (2, 9), (3, 5), (4, 1)]
    print(ids(nlargest(2, scores, key=lambda p: p[1])))
    print(ids(nsmallest(2, scores, key=lambda p: p[1])))
    print(ids(nlargest(3, scores, key=lambda p: p[1])))
    print(ids(nsmallest(3, scores, key=lambda p: p[1])))


if __name__ == "__main__":
    main()
