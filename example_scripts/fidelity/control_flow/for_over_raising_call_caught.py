# The exception raised by the call a for loop iterates over leaves the loop and is caught by the caller.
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
    for n in [2, -1, 0]:
        try:
            print(n, total(n))
        except ValueError:
            print(n, "negative")


if __name__ == "__main__":
    main()
