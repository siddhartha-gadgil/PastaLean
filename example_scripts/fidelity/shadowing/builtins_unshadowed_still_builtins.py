# Nothing here is shadowed, so each call and each builtin passed as a value keeps its builtin meaning.
def stats(xs: list[int]) -> str:
    total = sum(xs)
    size = len(xs)
    high = max(total, size)
    return f"{total} {size} {high}"


def by_text(xs: list[int]) -> list[int]:
    return sorted(xs, key=str)


def parse(xs: list[str]) -> list[int]:
    return list(map(int, xs))


def main():
    print(stats([3, 4, 5]))
    print(stats([10]))
    print(by_text([10, 9, 100, 1]))
    print(parse(["7", "42", "-3"]))


if __name__ == "__main__":
    main()
