# Each pass of a range loop changes a different row through a name, and no pass reads a row an earlier pass changed.
def main():
    rows = [[0], [1], [2, 3]]
    for i in range(len(rows)):
        log = rows[i]
        log.append(1)
        print(len(log))


if __name__ == "__main__":
    main()
