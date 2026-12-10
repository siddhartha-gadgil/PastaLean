# A parameter or local named like a builtin is an ordinary variable there, and other functions still get the builtin.
def area(len: int, width: int) -> int:
    return len * width


def label(text: str) -> str:
    str = text.strip()
    return str.upper() + "!"


def describe(xs: list[int]) -> str:
    return str(len(xs)) + " items"


def main():
    for n in [10, 0, 7]:
        print(area(n, 5))
    for t in ["  box ", "", "x"]:
        print(label(t))
    for xs in [[4, 5, 6], [], [1]]:
        print(describe(xs))


if __name__ == "__main__":
    main()
