# CPython prints "2": rows[0] and rows[1] are the one list x, so the append through log is seen at rows[1].
def main():
    x = [0]
    rows = [x, x]
    log = rows[0]
    log.append(5)
    print(len(rows[1]))


if __name__ == "__main__":
    main()
