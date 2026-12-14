# User functions named sum and abs replace the builtins, even though their signatures fit the builtin calls.
def sum(xs: list[int]) -> int:
    return 100


def abs(x: int) -> int:
    return x + 1


def total(xs: list[int]) -> int:
    return sum(xs)


def main():
    print(total([1, 2, 3]))
    print(total([]))
    print(abs(-5))
    print(abs(4))


if __name__ == "__main__":
    main()
