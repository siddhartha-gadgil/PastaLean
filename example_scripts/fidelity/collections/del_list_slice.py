# `del xs[a:b:c]` removes the elements the slice selects, with the same bounds rules as reading the slice.
# Lists built from a literal and only indexed, measured and iterated are deleted from the same way.
def tail_trimmed(xs: list[int], i: int) -> list[int]:
    ys = list(xs)
    del ys[i:]
    return ys


def trimmed_literals():
    xs = [5, 3, 8, 1, 9]
    del xs[1:3]
    print(len(xs))
    for x in xs:
        print(x)
    ys = [7, 6, 5, 4]
    del ys[0]
    print(len(ys))
    for y in ys:
        print(y)


def main():
    base = [10, 20, 30, 40, 50]
    print(tail_trimmed(base, 2))
    print(tail_trimmed(base, 0))
    print(tail_trimmed(base, 7))
    print(tail_trimmed(base, -2))
    ys = list(base)
    del ys[1:3]
    print(ys)
    ys = list(base)
    del ys[:2]
    print(ys)
    ys = list(base)
    del ys[::2]
    print(ys)
    ys = list(base)
    del ys[1::2]
    print(ys)
    ys = list(base)
    del ys[::-2]
    print(ys)
    ys = list(base)
    del ys[4:1]
    print(ys)
    ys = list(base)
    del ys[:]
    print(ys)
    ys = list(base)
    zs = list(base)
    del ys[0], zs[3:]
    print(ys)
    print(zs)
    ys = list(base)
    del ys[1]
    print(ys)
    print(base)
    trimmed_literals()


if __name__ == "__main__":
    main()
