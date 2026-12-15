# CPython prints "4" and "4": the first loop extends each row in place, and the second loop reads those rows.
def main():
    rows = [[0], [1]]
    for i in range(len(rows)):
        log = rows[i]
        log += [7] * 2
    for i in range(len(rows)):
        log = rows[i]
        log.append(5)
        print(len(log))


if __name__ == "__main__":
    main()
