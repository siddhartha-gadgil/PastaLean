# A helper that copies its argument before changing it, called directly and through another function: the caller's list keeps its elements.
def with_total(row: list[int]) -> list[int]:
    row = list(row)
    row.append(sum(row))
    return row


def total_of(row: list[int]) -> int:
    return sum(with_total(row))


def main():
    rows: list[list[int]] = []
    rows.append([1, 2])
    rows.append([5])
    out: list[list[int]] = []
    for r in rows:
        out.append(with_total(r))
    print(len(rows[0]), len(rows[1]), sum(rows[0]), sum(rows[1]))
    print(len(out[0]), len(out[1]), out[0][2], out[1][1])
    totals: list[int] = []
    for r in rows:
        totals.append(total_of(r))
    print(totals, len(rows[0]), len(rows[1]))


if __name__ == "__main__":
    main()
