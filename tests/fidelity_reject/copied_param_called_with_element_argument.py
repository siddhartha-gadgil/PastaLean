# CPython prints "[[[1, 2]]]"; storing the helper's changed copy back into g[0] prints "[[[1, 2, 3]]]".
def with_total(row: list[int]) -> None:
    row = list(row)
    row.append(sum(row))


def main():
    grid = [[[1, 2]]]
    for g in grid:
        with_total(g[0])
    print(grid)


if __name__ == "__main__":
    main()
