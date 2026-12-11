# A for loop over the call of a function that cannot raise keeps iterating the returned list.
def mk(n: int) -> list[int]:
    return [n, n + 1, n + 2]


def total(n: int) -> int:
    s = 0
    for b in mk(n):
        s = s + b
    return s


def main():
    for n in [0, 1, 5]:
        print(n, total(n))


if __name__ == "__main__":
    main()
