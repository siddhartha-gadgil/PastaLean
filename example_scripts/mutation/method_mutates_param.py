"""A method mutating a NON-`self` parameter. Python passes the container by reference, so the
caller sees the append; under Lean's value semantics the parameter has to be handed back on the
return and rebound at the call site, as a top-level mutator's is. The mutation used to be dropped
silently: `s.fill(a)` emitted `let _ := S.fill s a` and the caller's `a` stayed empty.

Covers the shapes the rewrite has to get right: a void mutator, a method that mutates a parameter
AND returns a value (and mutates `self` as well), a method reached through `self`, an inherited
one, and a call sitting inside a larger expression."""


class Collector:
    def __init__(self):
        self.seen = 0

    def fill(self, xs):
        xs.append(1)

    def take(self, xs, v):
        xs.append(v)
        self.seen = self.seen + 1
        return len(xs)

    def fill_twice(self, xs):
        self.fill(xs)
        self.fill(xs)


class Tagged(Collector):
    def tag(self, counts, key):
        counts[key] = counts.get(key, 0) + 1


def main():
    c = Collector()
    a = []
    c.fill(a)
    c.fill_twice(a)
    print(a)
    print(c.take(a, 9))
    print(a)
    print(c.seen)

    t = Tagged()
    b = []
    t.fill_twice(b)
    print(b)
    d = {"x": 1}
    t.tag(d, "x")
    t.tag(d, "y")
    print(d["x"])
    print(d["y"])


if __name__ == "__main__":
    main()
