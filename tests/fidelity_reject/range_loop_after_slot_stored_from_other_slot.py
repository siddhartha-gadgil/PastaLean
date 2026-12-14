# CPython prints "2" and "3": rows[1] is rows[0], so the second pass changes the list the first pass changed.
def main():
    rows = [[0], [1]]
    rows[1] = rows[0]
    for i in range(len(rows)):
        log = rows[i]
        log.append(5)
        print(len(log))


if __name__ == "__main__":
    main()
