# CPython prints "2": rows[1].append(rows[0][0]) stores that list itself, so rows[1][1] is cell.
def main():
    rows = [[[0]], [[1]]]
    rows[1].append(rows[0][0])
    cell = rows[0][0]
    cell.append(5)
    print(len(rows[1][1]))


if __name__ == "__main__":
    main()
