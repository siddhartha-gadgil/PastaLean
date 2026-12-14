# CPython prints "1", "1", "1", "1" and "2": range(-2, 3) reaches rows[2] twice, as -2 and as 2.
def main():
    rows = [[0], [1], [2], [3]]
    for i in range(-2, 3):
        print(len(rows[i]))
        log = rows[i]
        log.append(5)


if __name__ == "__main__":
    main()
