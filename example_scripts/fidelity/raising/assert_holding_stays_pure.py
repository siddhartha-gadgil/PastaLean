# An assert that holds changes nothing, and no handler is involved.
def clamp(n: int) -> int:
    assert n >= 0
    if n > 10:
        return 10
    return n


def main():
    for n in [0, 3, 10, 12]:
        print(clamp(n))


if __name__ == "__main__":
    main()
