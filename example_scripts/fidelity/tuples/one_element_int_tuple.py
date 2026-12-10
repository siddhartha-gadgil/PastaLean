# A one-element tuple of an int is a sequence of one item, and `(0,) * n` repeats it.


def sum_of_wrapped(n: int) -> int:
    total = 0
    for v in (n,):
        total = total + v
    return total


def wrapped_length(n: int) -> int:
    return len((n,))


def zeros_length(n: int) -> int:
    t = (0,) * n
    return len(t)


def main():
    for n in range(-2, 3):
        print(n, sum_of_wrapped(n), wrapped_length(n))
    for n in range(6):
        print(n, zeros_length(n))


if __name__ == "__main__":
    main()
