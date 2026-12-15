# CPython prints "2", "2" and "3": rows[-1] is rows[1], so the last pass reads the row the second pass changed.
def main():
    rows = [[0], [1]]
    for i in range(-1, len(rows)):
        log = rows[i]
        log.append(5)
        print(len(log))


if __name__ == "__main__":
    main()
