# CPython prints "2": on the second pass i is set to 0 before rows[i] is read, and the first pass changed rows[0].
def main():
    rows = [[0], [1]]
    for i in range(len(rows)):
        if i == 1:
            i = 0
            print(len(rows[i]))
        log = rows[i]
        log.append(5)


if __name__ == "__main__":
    main()
