# CPython prints "[[[9]], [[9]]]"; a value copy of each element prints "[[[1]], [[2]]]".
def mark(row: list[list[int]]) -> None:
    row = list(row)
    row[0][0] = 9


def main():
    grid = [[[1]], [[2]]]
    for g in grid:
        mark(g)
    print(grid)


if __name__ == "__main__":
    main()
