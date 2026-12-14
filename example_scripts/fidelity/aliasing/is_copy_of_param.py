# A copy built in a function is a new object, never the one its parameter was given.
def alias_flags(xs: list[int]) -> int:
    ys = xs
    zs = xs[:]
    return (1 if ys is xs else 0) * 100 + (1 if zs is xs else 0) * 10 + (1 if zs is not xs else 0)


def main():
    print(alias_flags([1, 2]), alias_flags([3]))


if __name__ == "__main__":
    main()
