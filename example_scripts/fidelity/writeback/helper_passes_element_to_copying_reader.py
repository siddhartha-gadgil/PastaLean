# A helper called on the variable of a loop over a list of lists appends a value that another function reads from a sorted copy of its argument.
def smallest(row: list[int]) -> int:
    row = sorted(row)
    return row[0]


def tag(row: list[int]) -> None:
    row.append(smallest(row))


def main():
    rows: list[list[int]] = []
    rows.append([3, 1])
    rows.append([2])
    for r in rows:
        tag(r)
    print(rows[0], rows[1])


if __name__ == "__main__":
    main()
