# `sum(xs, start)` with a start value that is not a number: a list start concatenates lists.
def flatten(rows: list[list[int]]) -> list[int]:
    return sum(rows, [])


def main():
    tables = [[], [[1]], [[1, 2], [3]], [[], []], [[5], [], [6, 7]], [[0, 0], [0]], [[9, 8, 7]], [[1], [2], [3], [4]]]
    for i in range(len(tables)):
        out = flatten(tables[i])
        print(i, len(out), sum(out, 100))
    print(sum([1, 2, 3], 10))
    print(sum([True, False, True], 5))
    print(sum([1, 2], start=3))
    empty: list[int] = []
    print(sum(empty, 7))
    print(sum([1, 2, 3]))
    print(flatten([[2, 4], [6]]))


if __name__ == "__main__":
    main()
