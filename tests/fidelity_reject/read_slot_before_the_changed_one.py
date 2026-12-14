# CPython prints "2": i is 0, so rows[i - 1] is rows[-1], the list that last changed.
def main():
    rows = [[0]]
    i = len(rows) - 1
    last = rows[i]
    last.append(5)
    print(len(rows[i - 1]))


if __name__ == "__main__":
    main()
