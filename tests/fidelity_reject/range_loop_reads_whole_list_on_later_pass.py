# CPython prints "[[0, 5], [1], [2]]": the first pass changed rows[0], and the second pass reads the whole list.
def main():
    rows = [[0], [1], [2]]
    for i in range(len(rows)):
        if i == 1:
            print(rows)
        log = rows[i]
        log.append(5)


if __name__ == "__main__":
    main()
