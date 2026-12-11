# CPython prints "2 2": each row is changed in place before the loop variable is rebound.
def main():
    rows = [[1], [2]]
    for row in rows:
        row.append(0)
        row = [0]
    print(len(rows[0]), len(rows[1]))


if __name__ == "__main__":
    main()
