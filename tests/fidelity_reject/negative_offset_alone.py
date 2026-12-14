# CPython prints "2": at i = 0, rows[i - 1] is rows[-1], which is the row last just changed.
def main():
    rows = [[0]]
    for i in range(len(rows)):
        last = rows[i]
        last.append(5)
        print(len(rows[i - 1]))


if __name__ == "__main__":
    main()
