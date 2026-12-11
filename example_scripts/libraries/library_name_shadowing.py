"""User functions whose names collide with library members this program never imports.

Each name below also exists in `collections`, `itertools` or `bisect`. Nothing is imported, so
every call must resolve to the definition right here — a library behaviour may only be reached
through an import.

A user function named `Counter` belongs here too, but trips an unrelated defect: `classRegistry`
persists for the life of the backend process, so an earlier file's `class Counter` makes this one's
`Counter(...)` lower to `Counter.new` (see TODO.md).
"""


def OrderedDict(pairs):
    return len(pairs)


def count(xs, target):
    total = 0
    for x in xs:
        if x == target:
            total += 1
    return total


def deque(xs):
    return xs[::-1]


def chain(a, b):
    return a + b


def insort(xs, v):
    xs.append(v)
    xs.sort()
    return xs


def product(a, b):
    return a * b


def accumulate(xs):
    best = 0
    for x in xs:
        best += x
    return best


def main():
    print(OrderedDict([1, 2, 3]))
    print(count([1, 2, 2, 3], 2))
    print(deque([1, 2, 3]))
    print(chain([1, 2], [3]))
    print(insort([3, 1], 2))
    print(product(6, 7))
    print(accumulate([1, 2, 3]))


if __name__ == "__main__":
    main()
