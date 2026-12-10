# CPython prints "2 1": the loop writes rows[0] before it leaves early.
def main():
    rows = [[1], [2], [3]]
    for row in rows:
        row.append(0)
        if len(row) > 1:
            break
    print(len(rows[0]), len(rows[1]))


if __name__ == "__main__":
    main()
