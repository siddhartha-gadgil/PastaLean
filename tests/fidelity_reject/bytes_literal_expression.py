# A bytes constant inside an expression is refused with a message that names the construct and its line.
def probe() -> int:
    return len(b"ab")


def main():
    print(probe())


if __name__ == "__main__":
    main()
