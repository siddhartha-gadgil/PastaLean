# `twice` imports `times_two` again inside its body, and `stepped` imports `OFFSET` only there.
from helper import times_two


def twice(n: int) -> int:
    from helper import times_two
    return times_two(times_two(n))


def stepped(n: int) -> int:
    from helper import OFFSET
    return n + OFFSET


def main():
    for n in [0, 3, -4, 10]:
        print(twice(n), stepped(n), times_two(n))


if __name__ == "__main__":
    main()
