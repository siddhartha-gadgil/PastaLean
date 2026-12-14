# CPython prints "2": holder[0] is rows[1], so the append to it is seen through rows[1].
def main():
    rows = [[0], [1]]
    holder = [rows[1]]
    holder[0].append(9)
    log = rows[0]
    log.append(5)
    print(len(rows[1]))


if __name__ == "__main__":
    main()
