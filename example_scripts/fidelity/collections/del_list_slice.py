# `del xs[a:b:c]` removes the elements the slice selects, with the same bounds rules as reading the slice.
def tail_trimmed(xs: list[int], i: int) -> list[int]:
    ys = list(xs)
    del ys[i:]
    return ys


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


if __name__ == "__main__":
    main()
