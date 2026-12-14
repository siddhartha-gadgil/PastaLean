# A local variable named sum holds a user function and is called by that name.
def fee_total(xs: list[int]) -> int:
    n = 0
    for x in xs:
        n = n + x
    return n + 100


def with_fee(xs: list[int]) -> int:
    sum = fee_total
    return sum(xs)


def main():
    rows = [[], [3], [1, 5, 2], [-4, -1], [10, 10], [0, 7, 7, 1], [100, 3, 99], [-5, 8, -2, 6]]
    for i in range(len(rows)):
        print(i, with_fee(rows[i]))


if __name__ == "__main__":
    main()
