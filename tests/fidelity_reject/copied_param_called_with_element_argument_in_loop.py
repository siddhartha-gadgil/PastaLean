# CPython prints "[[[1]], [[2, 3]]]"; storing the helper's changed copy back into e[0] prints "[[[1, 1]], [[2, 3, 1]]]".
def add_one(row: list[int]) -> None:
    row = list(row)
    row.append(1)


def main():
    lists = [[[1]], [[2, 3]]]
    for e in lists:
        add_one(e[0])
    print(lists)


if __name__ == "__main__":
    main()
