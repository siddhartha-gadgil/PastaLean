# A module with a self-test: its `main` and guard run only when this file is the program.
def double(n: int) -> int:
    return n * 2


def main():
    print("self-test", double(2))


if __name__ == "__main__":
    main()
