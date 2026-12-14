# CPython prints "1", "2" and "3": the function named range yields 0 three times, so every pass reads rows[0].
def range(n: int) -> list[int]:
    return [0, 0, 0]


def main():
    rows = [[0], [1], [2]]
    for i in range(len(rows)):
        print(len(rows[i]))
        log = rows[i]
        log.append(5)


if __name__ == "__main__":
    main()
