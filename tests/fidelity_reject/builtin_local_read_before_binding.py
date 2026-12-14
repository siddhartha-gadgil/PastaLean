# The function assigns len later, so len is a local variable for the whole function and the first use is a read before assignment.
def measure(n: int) -> int:
    r = len([1, 2, n])
    len = n
    return r + len


def main():
    print(measure(3))


if __name__ == "__main__":
    main()
