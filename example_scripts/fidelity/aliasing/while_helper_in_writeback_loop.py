# A loop that writes its rows back, with a while loop in its body that calls a nested helper.
def main():
    def below(v: int, limit: int) -> bool:
        return v < limit

    rows = []
    rows.append([1])
    rows.append([2, 3])
    rows.append([4, 5, 6])
    for row in rows:
        row.append(0)
        k = 0
        while below(k, len(row)):
            k += 1
        row.append(k)
    print(len(rows[0]), len(rows[1]), len(rows[2]), rows[0][2], rows[1][3], rows[2][4])


if __name__ == "__main__":
    main()
