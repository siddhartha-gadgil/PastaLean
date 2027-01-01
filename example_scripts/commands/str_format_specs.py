"""Format specs and f-string braces, against CPython.

A bare `0` in a format spec is Python's `=` alignment: the fill goes between the sign and the
digits. The same rule has to hold for the integer, radix and float conversions, because they share
one padding routine.
"""


def zero_padding() -> None:
    n = -5
    print(f"INV-{n:05d}")
    print(f"{0:05d}")
    print(f"{7:05d}")
    print("{:05d}".format(-5))
    print(f"{-42:06x}")
    print(f"{-42:06X}")
    print(f"{-5:08b}")
    print(f"{-1.5:07.2f}")
    print(f"{2.5:07.2f}")


def explicit_alignment() -> None:
    n = -42
    print(f"{n:>05d}")
    print(f"{n:<05d}")
    print(f"{n:^06d}")
    print(f"{n:=5d}")
    print(f"{n:*=6d}")
    print(f"{n:5d}")
    print(f"{n:<6d}|")


def braces() -> None:
    x = "a"
    print(f"{x}-${{NAME}}")
    print(f"${{{x}}}")
    print(f"{{{x}}}-{{{x}}}")
    print(f"{{literal}}")
    print("{{kept}}".format())


def main() -> None:
    zero_padding()
    explicit_alignment()
    braces()


if __name__ == "__main__":
    main()
