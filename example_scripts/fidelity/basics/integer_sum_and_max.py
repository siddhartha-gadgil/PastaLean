# Builtin reductions over lists of ints, and floor division and remainder with every sign combination.
def summarize_ints(xs: list[int]) -> str:
    total = sum(xs)
    high = max(xs)
    low = min(xs)
    size = len(xs)
    return f"sum={total} max={high} min={low} len={size}"


def division_row(a: int, b: int) -> str:
    q = a // b
    r = a % b
    back = q * b + r
    return f"{a} {b} {q} {r} {back}"


def main():
    data = [3, -1, 4, -1, 5, -9, 2, 6]
    negatives = [-2, -8, -5]
    single = [7]
    print(summarize_ints(data))
    print(sorted(data))
    print(summarize_ints(single))
    print(sorted(single))
    print(summarize_ints(negatives))
    print(sorted(negatives))
    numerators = [7, -7]
    divisors = [2, -2, 3, -3]
    for a in numerators:
        for b in divisors:
            print(division_row(a, b))


if __name__ == "__main__":
    main()
