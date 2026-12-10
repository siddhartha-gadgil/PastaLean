# Slice assignment on a list parameter (--heap): `xs[n:] = []` writes through the caller's list, which
# the function does not rebind, so the caller sees the shortened list. Covers clearing, trimming,
# and a bound at the end of the list.
def keep_head(xs: list[int], n: int) -> int:
    xs[n:] = []
    return len(xs)


if __name__ == "__main__":
    a = [1, 2, 3, 4]
    ka = keep_head(a, 0)
    print(0, ka, len(a), sum(a))  # 0 0 0 0
    b = [1, 2, 3, 4]
    kb = keep_head(b, 1)
    print(1, kb, len(b), sum(b))  # 1 1 1 1
    c = [1, 2, 3, 4]
    kc = keep_head(c, 2)
    print(2, kc, len(c), sum(c))  # 2 2 2 3
    d = [1, 2, 3, 4]
    kd = keep_head(d, 3)
    print(3, kd, len(d), sum(d))  # 3 3 3 6
    e = [1, 2, 3, 4]
    ke = keep_head(e, 4)
    print(4, ke, len(e), sum(e))  # 4 4 4 10
