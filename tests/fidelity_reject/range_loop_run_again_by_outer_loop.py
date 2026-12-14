# CPython prints "1", "1", "2" and "2": the second run of the inner loop reads the rows the first run changed.
def main():
    rows = [[0], [1]]
    for _ in range(2):
        for i in range(2):
            print(len(rows[i]))
            log = rows[i]
            log.append(5)


if __name__ == "__main__":
    main()
