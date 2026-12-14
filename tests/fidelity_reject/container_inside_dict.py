# CPython prints "2": holder["r"] is rows, so the store makes rows[1] the list rows[0] holds.
def main():
    rows = [[0], [1]]
    holder = {"r": rows}
    holder["r"][1] = holder["r"][0]
    log = rows[0]
    log.append(5)
    print(len(rows[1]))


if __name__ == "__main__":
    main()
