# CPython prints "2": i is -1, so log is rows[-1], which is rows[0], and rows[i + 1] is rows[0] too.
def main():
    rows = [[0]]
    for i in range(len(rows)):
        i -= 1
        log = rows[i]
        log.append(5)
        print(len(rows[i + 1]))
        break


if __name__ == "__main__":
    main()
