# CPython prints "0"; a value copy per name prints "5".
def zero_first(rows: list[list[int]]) -> None:
    rows = list(rows)
    rows[0][0] = 0


def main():
    grid = [[5, 6], [7]]
    view = grid
    zero_first(grid)
    print(view[0][0])


if __name__ == "__main__":
    main()
