# CPython prints "2": same(rows[1]) is rows[1] itself, so the append to other is seen through rows[1].
def same(x: list[int]) -> list[int]:
    return x


def main():
    rows = [[0], [1]]
    other = same(rows[1])
    other.append(9)
    log = rows[0]
    log.append(5)
    print(len(rows[1]))


if __name__ == "__main__":
    main()
