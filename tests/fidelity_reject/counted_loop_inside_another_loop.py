# CPython prints "2", "2", "3" and "3": the second run of the inner loop reads the rows the first run changed.
def main():
    rows = [[0], [1]]
    for rep in range(2):
        for i in range(len(rows)):
            log = rows[i]
            log.append(5)
            print(len(log))


if __name__ == "__main__":
    main()
