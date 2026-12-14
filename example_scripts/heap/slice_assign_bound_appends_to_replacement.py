# Under --heap, Python takes the replacement's items after a bound's call has appended to it.
def bump(src: list[int]) -> int:
    src.append(9)
    return 1


def splice_bumped(dst: list[int], src: list[int]) -> int:
    dst[0:bump(src)] = src
    return len(dst)


def splice_self(xs: list[int]) -> int:
    xs[0:bump(xs)] = xs
    return len(xs)


if __name__ == "__main__":
    a = [1, 2]
    b = [5]
    na = splice_bumped(a, b)
    print(0, na, len(a), sum(a), len(b), sum(b))  # 0 3 3 16 2 14
    c = [1, 2, 3]
    d = [6, 7]
    nc = splice_bumped(c, d)
    print(1, nc, len(c), sum(c), len(d), sum(d))  # 1 5 5 27 3 22
    e = [4]
    f = [3]
    ne = splice_bumped(e, f)
    print(2, ne, len(e), sum(e), len(f), sum(f))  # 2 2 2 12 2 12
    g = [1, 2, 3, 4]
    ng = splice_self(g)
    print(3, ng, len(g), sum(g))  # 3 9 9 37
    h = [8]
    nh = splice_self(h)
    print(4, nh, len(h), sum(h))  # 4 3 3 26
