# A comprehension variable, a match capture and a module variable named like a builtin are read as themselves.
sum = 10


def lens(lists: list[list[int]]) -> list[int]:
    return [len(list) for list in lists]


def scale(n: int) -> int:
    match n:
        case 0:
            return -1
        case abs if abs > 0:
            return abs * 10
        case _:
            return 0


def add_base(x: int) -> int:
    return x + sum


def main():
    print(lens([[1, 2], [], [3, 4, 5]]))
    print(scale(0), scale(3), scale(-2))
    print(add_base(1), add_base(-10))


if __name__ == "__main__":
    main()
