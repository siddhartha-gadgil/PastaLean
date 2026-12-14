# A recursive walk over two lists in step that changes both members while handing one of the lists back to itself.
def walk(xs: list[list[int]], ys: list[list[int]]) -> None:
    for a, b in zip(xs, ys):
        a.append(1)
        b.append(2)
        if len(a) > 9:
            t: list[list[int]] = []
            walk(t, xs)


def main():
    p: list[list[int]] = [[0], [0]]
    q: list[list[int]] = [[5], [5]]
    walk(p, q)
    print(p, q)


if __name__ == "__main__":
    main()
