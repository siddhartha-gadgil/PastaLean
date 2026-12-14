# CPython prints "2": the comprehension copies the list of rows, not the rows, so c is rows[1].
def main():
    rows = [[0], [1]]
    copy = [r for r in rows]
    c = copy[1]
    c.append(9)
    log = rows[0]
    log.append(5)
    print(len(rows[1]))


if __name__ == "__main__":
    main()
