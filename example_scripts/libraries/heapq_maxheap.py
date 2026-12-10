"""CPython's private max-heap half of `heapq`, which the converted library reaches by name."""
import heapq


def max_sort(xs):
    h = list(xs)
    heapq._heapify_max(h)
    out = []
    for _ in range(len(xs)):
        out.append(heapq._heappop_max(h))
    return out


def replace_top(xs, item):
    h = list(xs)
    heapq._heapify_max(h)
    top = heapq._heapreplace_max(h, item)
    heapq._siftup_max(h, 0)
    return (top, h)


if __name__ == "__main__":
    print(max_sort([3, 1, 4, 1, 5, 9, 2, 6]))
    print(max_sort(["pear", "fig", "apple"]))
    print(replace_top([9, 5, 4, 1, 3], 7))
