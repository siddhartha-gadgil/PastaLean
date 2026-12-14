# CPython prints "2", "2" and "3": log is rows[i], so the append through log is seen at once through rows[i].
def main():
    rows = [[0], [1], [2, 3]]
    for i in range(len(rows)):
        log = rows[i]
        log.append(5)
        print(len(rows[i]))


if __name__ == "__main__":
    main()
