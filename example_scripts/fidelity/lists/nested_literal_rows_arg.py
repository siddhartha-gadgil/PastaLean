# A table of rows written as a list of non-empty list displays, each row passed to a list[int] parameter.
def first_two(xs: list[int]) -> int:
    return xs[0] + xs[1]


def main():
    rows = [[1, 2], [3, 4], [0, 0], [-4, -1], [10, 10], [7, 7], [100, 3], [-5, 8]]
    for i in range(len(rows)):
        print(i, first_two(rows[i]))


if __name__ == "__main__":
    main()
