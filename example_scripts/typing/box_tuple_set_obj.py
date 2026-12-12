"""Every element kind that a dynamic (`PyAny`) container must be able to hold.

`PyAny` originally had arms only for the scalars plus `list` and `dict`, so a container that
widened to `list[any]` rejected a tuple, a set, a class instance or a bare `None` with a raw Lean
type mismatch. Each branch below forces the widening by writing two different element types.
"""


class Point:
    def __init__(self, x, y):
        self.x = x
        self.y = y


def tuples(flag):
    h = []
    if flag:
        h.append((1, 2))
    else:
        h.append("pair")
    return h


def sets(flag):
    h = []
    if flag:
        h.append({1, 2})
    else:
        h.append("set")
    return h


def objects(flag):
    h = []
    if flag:
        h.append(Point(1, 2))
    else:
        h.append("point")
    return len(h)


def nones():
    xs = [1, "a", 2.5, True]
    xs.append(None)
    return xs


def tuple_ops():
    t = (3, 1, 2)
    mixed = [t, "t"]
    first = mixed[0]
    # `1 in first` is NOT here: a boxed receiver with a concrete needle has no instance, because
    # `PyContains`'s needle is an `outParam`. Tracked in TODO.md.
    return (len(first), first[0], sorted(first))


def main():
    print(tuples(True))
    print(tuples(False))
    print(sets(True))
    print(objects(True))
    print(nones())
    print(tuple_ops())
    print([(1, 2), (3, 4)])
    print([(1, 2, 3), "x"])


if __name__ == "__main__":
    main()
