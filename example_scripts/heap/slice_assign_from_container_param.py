# Slice assignment on a list parameter whose replacement is another list parameter (--heap): the
# elements of `src` are copied into `dst[lo:hi]`, and `src` keeps its own length.
def splice(dst: list[int], lo: int, hi: int, src: list[int]) -> int:
    dst[lo:hi] = src
    return len(dst)


if __name__ == "__main__":
    a = [1, 2, 3, 4, 5]
    b = [10, 20]
    na = splice(a, 1, 3, b)
    print(na, len(a), sum(a), len(b))  # 5 5 40 2
    c = [1, 2, 3]
    d = [7, 8, 9, 10]
    nc = splice(c, 0, 1, d)
    print(nc, len(c), sum(c), len(d))  # 6 6 39 4
