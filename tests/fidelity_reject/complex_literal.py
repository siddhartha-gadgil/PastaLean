# A complex constant is refused with a message that names the construct and its line.
def probe() -> int:
    z = 1j
    return 1


def main():
    print(probe())


if __name__ == "__main__":
    main()
