# A chained assignment that rebinds a parameter name stays local: the caller's variable is unchanged.
def shifted_twice(n: int, xs: list[int]) -> int:
    n = m = n + len(xs)
    return n + m


def main():
    n = 4
    xs: list[int] = [1, 2, 3]
    print(shifted_twice(n, xs), n, len(xs))


if __name__ == "__main__":
    main()
