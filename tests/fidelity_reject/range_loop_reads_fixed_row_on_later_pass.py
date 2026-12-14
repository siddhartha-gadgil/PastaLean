# CPython prints "2": the first pass changed rows[0], and the second pass reads rows[0] by a constant index.
def main():
    rows = [[0], [1], [2]]
    for i in range(len(rows)):
        if i == 1:
            print(len(rows[0]))
        log = rows[i]
        log.append(5)


if __name__ == "__main__":
    main()
