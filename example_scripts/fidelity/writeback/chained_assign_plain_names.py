# A chained assignment to plain local names changes nothing outside the function.
def doubled(n: int, xs: list[int]) -> int:
    a = b = n + 1
    return a + b + len(xs)


def main():
    xs: list[int] = [1, 2, 3]
    print(doubled(4, xs), len(xs))
    print(doubled(0, xs), len(xs))


if __name__ == "__main__":
    main()
