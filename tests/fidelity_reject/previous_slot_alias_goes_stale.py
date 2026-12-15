# CPython prints "2": for one row, rows[i - 1] is rows[i], so b is the list a appended to.
def main():
    rows = [[0]]
    for i in range(len(rows)):
        a = rows[i]
        b = rows[i - 1]
        a.append(5)
        print(len(b))


if __name__ == "__main__":
    main()
