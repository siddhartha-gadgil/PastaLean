# A function that returns only from inside a loop passes its list to a function that sorts each row, then searches the sorted rows.
def sort_rows(rows: list[list[int]]) -> None:
    for r in rows:
        r.sort()


def first_positive_row(rows: list[list[int]]) -> int:
    sort_rows(rows)
    i = 0
    while True:
        if rows[i][0] > 0:
            return i
        i += 1


def main():
    print(first_positive_row([[3, -1], [2, 5], [4, 1]]))
    print(first_positive_row([[-2, -1], [-5, 7], [0, 9], [6, 6]]))


if __name__ == "__main__":
    main()
