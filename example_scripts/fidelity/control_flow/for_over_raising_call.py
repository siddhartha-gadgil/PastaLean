# A for loop directly over the call of a function that can raise.
def mk(n: int) -> list[int]:
    if n < 0:
        raise ValueError("negative")
    return [n, n + 1, n + 2]


def total(n: int) -> int:
    s = 0
    for b in mk(n):
        s = s + b
    return s


def main():
    for n in [0, 1, 5, 10]:
        print(n, total(n))


if __name__ == "__main__":
    main()
