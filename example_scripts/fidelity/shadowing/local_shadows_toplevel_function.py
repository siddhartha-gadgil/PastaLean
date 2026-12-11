# A local named like a top-level function refers to the local inside its own function.
def score(a: int, b: int) -> int:
    return a * 10 + b


def limit() -> int:
    return 10


def best(a: int, b: int) -> int:
    score = a + b
    return score * 2


def capped(x: int) -> int:
    limit = x * 2
    return limit + 1


def pair_total(a: int, b: int) -> int:
    score, limit = a + 1, b + 2
    return score + limit


def main():
    pairs = [(1, 2), (0, 0), (-3, 5)]
    for a, b in pairs:
        print(score(a, b), best(a, b), capped(a), pair_total(a, b))
    print(limit())


if __name__ == "__main__":
    main()
