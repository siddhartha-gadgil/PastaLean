# Slice assignment on a list parameter whose upper bound calls a function that appends to the same list
# (--heap). Python evaluates the bounds before it replaces the slice, so the slice is cut from the list as
# the call left it.
def grow(xs: list[int]) -> int:
    xs.append(5)
    return 2


def clear_front(xs: list[int]) -> int:
    xs[0:grow(xs)] = []
    return len(xs)


if __name__ == "__main__":
    a = [1, 2, 3, 4]
    ka = clear_front(a)
    print(0, ka, len(a), sum(a))  # 0 3 3 12
    b = [8, 9]
    kb = clear_front(b)
    print(1, kb, len(b), sum(b))  # 1 1 1 5
    c = [6]
    kc = clear_front(c)
    print(2, kc, len(c), sum(c))  # 2 0 0 0
    d = [1, 1, 1]
    kd = clear_front(d)
    print(3, kd, len(d), sum(d))  # 3 2 2 6
