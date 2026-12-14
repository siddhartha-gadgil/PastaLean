# Rows of a nested list display, each bound by a for loop and passed to a list[int] parameter.
def first_item(xs: list[int]) -> int:
    return xs[0]


def main():
    rows = [[1, 2], [3, 4], [0, 0], [-4, -1], [10, 10], [7, 7]]
    for row in rows:
        print(first_item(row))


if __name__ == "__main__":
    main()
