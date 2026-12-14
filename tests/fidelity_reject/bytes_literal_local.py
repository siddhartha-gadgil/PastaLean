# A bytes constant assigned to a local is refused with a message that names the construct and its line.
def probe() -> int:
    x = b"\n"
    return 1


def main():
    print(probe())


if __name__ == "__main__":
    main()
