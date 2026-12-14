# An Optional local tested with is None and read again in the elif branch and after the test.
def label(n: int) -> str:
    found = None
    if n > 0:
        found = n
    if found is None:
        return "none"
    elif found > 100:
        return "big"
    return "small"


def main():
    print(label(0))
    print(label(5))
    print(label(500))


if __name__ == "__main__":
    main()
