# CPython prints "1" and then "2": the second pass reads rows[1], which the first pass changed.
def main():
    rows = [[0], [1], [2]]
    for i in range(1, len(rows)):
        print(len(rows[i - 1]))
        log = rows[i]
        log.append(5)


if __name__ == "__main__":
    main()
