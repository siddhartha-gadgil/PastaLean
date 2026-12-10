"""`iter(xs)` is a CURSOR: every consumer resumes where the last one stopped.

Each function pairs a partial consumer with a later one, which is the shape that distinguishes a
cursor from PastaLean's older whole-list model (where the second consumer restarted).
"""


def break_then_resume(xs):
    it = iter(xs)
    first = []
    for e in it:
        first.append(e)
        if e > 3:
            break
    rest = []
    for e in it:
        rest.append(e)
    return (first, rest)


def step_then_rest(xs):
    it = iter(xs)
    a = next(it, -1)
    b = next(it, -1)
    rest = []
    for e in it:
        rest.append(e)
    return (a, b, rest)


def drain_then_resume(xs):
    """A draining consumer leaves nothing: the second loop runs zero times."""
    it = iter(xs)
    seen = sorted(it)
    again = []
    for e in it:
        again.append(e)
    return (seen, again)


def zip_prefix(xs, n):
    """`zip(range(n), it)` takes exactly `n` elements — `range` is first so the zip stops before
    pulling one too many."""
    it = iter(xs)
    pairs = list(zip(range(n), it))
    tail = []
    for e in it:
        tail.append(e)
    return (pairs, tail)


if __name__ == "__main__":
    print(break_then_resume([1, 2, 5, 7, 9]))
    print(break_then_resume([1, 2]))
    print(step_then_rest([8, 6, 7]))
    print(step_then_rest([]))
    print(drain_then_resume([3, 1, 2]))
    print(zip_prefix([5, 1, 4, 2, 3], 2))
    print(zip_prefix([5], 3))
