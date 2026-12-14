# Slice assignment on a list parameter whose replacement calls a function that appends to the same list
# (--heap). Python evaluates the right side first, so the slice is replaced in the list as the call left
# it: the appended 9 stays at the end.
def tag_end(xs: list[int]) -> int:
    xs.append(9)
    return 7


def replace_front(xs: list[int], n: int) -> int:
    xs[0:n] = [tag_end(xs)]
    return len(xs)


if __name__ == "__main__":
    a = [1, 2, 3, 4]
    ka = replace_front(a, 0)
    print(0, ka, len(a), sum(a))  # 0 6 6 26
    b = [1, 2, 3, 4]
    kb = replace_front(b, 1)
    print(1, kb, len(b), sum(b))  # 1 5 5 25
    c = [1, 2, 3, 4]
    kc = replace_front(c, 2)
    print(2, kc, len(c), sum(c))  # 2 4 4 23
    d = [1, 2, 3, 4]
    kd = replace_front(d, 3)
    print(3, kd, len(d), sum(d))  # 3 3 3 20
    e = [1, 2, 3, 4]
    ke = replace_front(e, 4)
    print(4, ke, len(e), sum(e))  # 4 2 2 16
