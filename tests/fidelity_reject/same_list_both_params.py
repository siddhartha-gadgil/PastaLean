# CPython prints "3 1 2": both parameters are the one list.
def grow(xs: list[int], ys: list[int]) -> None:
    xs.append(1)
    ys.append(2)


def main():
    a = [0]
    grow(a, a)
    print(len(a), a[1], a[2])


if __name__ == "__main__":
    main()
