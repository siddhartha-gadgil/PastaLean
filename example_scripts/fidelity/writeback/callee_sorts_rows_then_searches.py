# A function that sorts the rows of its list parameter, then searches them in a loop that only ends by returning.
def first_positive_row(rows: list[list[int]]) -> int:
    for r in rows:
        r.sort()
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
