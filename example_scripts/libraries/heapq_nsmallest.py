"""CPython's `heapq.nsmallest` on its `key is None` path, through a stateful `iter(...)`.

`zip(range(n), it)` takes the first `n` elements and the later `for elem in it` resumes after them
— the shape PastaLean could not express before `iter` became a cursor. The one deviation from
CPython's text is the empty-heap exit, which returns `result` (a list of PAIRS) where every other
return gives a list of ELEMENTS; CPython gets away with it because `result` is empty there.
"""
from heapq import _heapify_max, _heapreplace_max


def nsmallest(n, iterable):
    it = iter(iterable)
    result = [(elem, i) for i, elem in zip(range(n), it)]
    if not result:
        return []
    _heapify_max(result)
    top = result[0][0]
    order = n
    _heapreplace = _heapreplace_max
    for elem in it:
        if elem < top:
            _heapreplace(result, (elem, order))
            top, _order = result[0]
            order += 1
    result.sort()
    return [elem for (elem, order) in result]


if __name__ == "__main__":
    print(nsmallest(2, [5, 1, 4, 2, 3]))
    print(nsmallest(4, [5, 1, 4, 2, 3]))
    print(nsmallest(0, [5, 1]))
    print(nsmallest(3, [9, 8, 7, 6, 5, 4]))
    print(nsmallest(3, ["pear", "fig", "apple", "date"]))
