# CPython prints "2" and "3": same returns rows[1] itself, so other.append(9) changes the row the loop reads.
def same(_x: list[int]) -> list[int]:
    return _x


def main():
    rows = [[0], [1]]
    other = same(_x=rows[1])
    other.append(9)
    for i in range(len(rows)):
        log = rows[i]
        log.append(5)
        print(len(log))


if __name__ == "__main__":
    main()
