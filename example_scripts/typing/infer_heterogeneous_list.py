# A container whose elements disagree in type widens to `list[Any]` and each element boxes into
# PyAny at the write site — literal, append, and loop alike. The boxed list is then read back
# through the PyAny protocol twins: index, iterate, `len`, print.
#
# PyAny represents int / bool / str / float / list / dict / None. A tuple, a set or a class
# instance has no constructor of its own, and a bare `None` written into an already-boxed container
# is emitted as `Option.none`; both are still rejected. See TODO.md.


def mixed_literal():
    xs = [1, "a", True, None, [2, 3], {"k": 4}]
    total = 0
    for _ in xs:
        total = total + 1
    return xs, total, xs[1], len(xs)


# Built branch-by-branch: `int` on one path, `str` on the other.
def mixed_appends(flag):
    h = []
    if flag:
        h.append(7)
    else:
        h.append("seven")
    h.append([1, 2])
    return h


# Built in a loop, alternating element types.
def mixed_loop(n):
    out = []
    for i in range(n):
        if i % 2 == 0:
            out.append(i)
        else:
            out.append(str(i))
    return out


if __name__ == "__main__":
    xs, total, second, size = mixed_literal()
    print(xs)
    print(total, second, size)
    print(mixed_appends(True))
    print(mixed_appends(False))
    print(mixed_loop(5))
