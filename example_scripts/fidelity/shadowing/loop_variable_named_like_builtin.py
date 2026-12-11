# A loop variable named like a builtin is that variable inside its own loop.
def total(ids: list[int]) -> int:
    t = 0
    for id in ids:
        t = t + id
    return t


def weighted(pairs: list[tuple[int, int]]) -> int:
    t = 0
    for key, sum in pairs:
        t = t + key * sum
    return t


def last_or_zero(ids: list[int]) -> int:
    last = 0
    for id in ids:
        last = id
    id = 0
    return last + id


def main():
    rows = [[], [4], [1, 2, 3], [-5, 5], [10, 20, 30, 40]]
    for i in range(len(rows)):
        print(i, total(rows[i]), last_or_zero(rows[i]))
    print(weighted([(1, 2), (3, 4)]), weighted([]), weighted([(-2, 5), (0, 9), (10, 3)]))


if __name__ == "__main__":
    main()
