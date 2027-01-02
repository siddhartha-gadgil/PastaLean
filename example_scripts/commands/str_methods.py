"""String behaviour against CPython: format specs, whitespace, and Unicode.

Python's `str` is Unicode, so case mapping, classification and `int()` have to answer for every
script rather than for ASCII alone. A character can map to more than one under `upper()`, a capital
sigma lowercases differently depending on what surrounds it, and the whitespace set `strip()` uses
is wider than the four ASCII blanks. Formatting has its own rule that is easy to get wrong: a bare
`0` in a format spec is Python's `=` alignment, so the fill goes between the sign and the digits.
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


def whitespace_set() -> None:
    wide = chr(0x3000) + "ref" + chr(0x3000)
    print(len(wide.strip()))
    print(len((chr(0x1680) + "ref").strip()))
    print(len((chr(0x2009) + "ref").strip()))
    print(len((chr(0x205F) + "ref").strip()))
    print(len((chr(0x200B) + "ref").strip()))
    print(chr(0x3000).isspace(), chr(0x200B).isspace())
    print(len(("a" + chr(0x3000) + "b").split()))


def explicit_space() -> None:
    print(len("\ta\t".strip(" ")))
    print(len(" \ta\t ".strip(" ")))
    print(len("  a ".lstrip(" ")))
    print(len(" a  ".rstrip(" ")))
    print(len("\ta".lstrip(" ")))
    print("xyxhelloxy".strip("xy"))


def line_boundaries() -> None:
    print(len(("a" + chr(11) + "b").splitlines()))
    print(len(("a" + chr(12) + "b").splitlines()))
    print(len(("a" + chr(0x85) + "b").splitlines()))
    print(len(("a" + chr(0x2028) + "b").splitlines()))
    print(len(("a" + chr(0x1F) + "b").splitlines()))
    print(len("a\r\nb".splitlines()))
    print("a\r\nb\n".splitlines(keepends=True))
    print("a\nb".splitlines(True))


def tabs_and_ascii() -> None:
    print("a\tb".expandtabs(4))
    print("a\tb".expandtabs())
    print("ab\tc".expandtabs(3))
    print("abc\td".expandtabs(3))
    print("abc".isascii(), "".isascii(), chr(0xE9).isascii())


def encoding() -> None:
    print(len(chr(0x20AC).encode("utf-8")))
    print(len(chr(0xDF).encode("utf-8")))
    print(len(chr(0xDF).encode("latin-1")))
    print(len("abc".encode()))
    print(chr(0x20AC).encode("utf-8"))
    print("abc".encode("ascii"))
    print(chr(0x20AC).encode("utf-8").decode("utf-8"))
    print("abc".encode().decode())


def case_mapping() -> None:
    print(len(chr(0xDF).upper()))
    print(chr(0xDF).upper())
    print(chr(0xE9).upper() == chr(0xC9))
    print(chr(0x391).lower(), chr(0x3A3).lower())
    print(ord((chr(0x391) + chr(0x3A3)).lower()[1]))
    print(ord((chr(0x391) + chr(0x3A3) + chr(0x391)).lower()[1]))
    print(len(chr(0x130).lower()))
    print(chr(0xFB00).upper())
    print("STRASSE".lower(), "Grusse".upper())


def folding_and_title() -> None:
    print(chr(0xDF).casefold())
    print(chr(0x3A3).casefold(), chr(0x3C2).casefold())
    print("ab c'd".title())
    print(chr(0x1C5), chr(0x1C5).title(), chr(0x1C5).upper(), chr(0x1C5).lower())
    print(chr(0x1C5).swapcase())
    print("hello world".capitalize(), chr(0xDF).capitalize())
    print(("gree" + chr(0x3A3)).title())
    print("aBc".swapcase(), chr(0xE9).swapcase())


def classification() -> None:
    print(chr(0xE9).isalpha(), chr(0x663).isdigit(), chr(0x391).isalpha())
    print(chr(0xB2).isdigit(), chr(0xB2).isdecimal(), chr(0xB2).isnumeric())
    print(chr(0xBD).isdigit(), chr(0xBD).isnumeric())
    print(chr(0x663).isdecimal(), chr(0x663).isnumeric())
    print(chr(0xE9).isalnum(), chr(0x663).isalnum())
    print(chr(0xE9).islower(), chr(0xC9).isupper(), chr(0x1C5).islower(), chr(0x1C5).isupper())
    print("abc".islower(), "ABC".isupper(), "".islower(), "123".islower())


def integers() -> None:
    print(int(chr(0x663)))
    print(int(chr(0x663) + chr(0x664)))
    print(int("  42  "))
    print(int("\x0b42\x0c"))
    print(int(chr(0xA0) + "42" + chr(0x3000)))
    print(int("-1_000"))
    print(int("ff", 16), int("z", 36))


def identifiers_and_printing() -> None:
    print("x1".isidentifier(), "1x".isidentifier(), "".isidentifier(), "_".isidentifier())
    print((chr(0xE9) + "x").isidentifier(), ("x" + chr(0xE9)).isidentifier())
    print("ab c".isprintable(), "".isprintable(), "a\tb".isprintable())
    print(chr(0xAD).isprintable(), chr(0xE9).isprintable(), chr(0x2028).isprintable())


def representation() -> None:
    print(repr(chr(7)), repr(chr(0x7F)))
    print(repr("a" + chr(0) + "b"), repr(chr(0x1B)))
    print(repr(chr(0x80)), repr(chr(0xA0)), repr(chr(0xAD)))
    print(repr(chr(0x2028)), repr(chr(0xFEFF)), repr(chr(0xFFFF)))
    print(repr(chr(0xE9)), repr(chr(0x391)))
    print(repr(chr(0xE0001)))
    print(repr("'" + chr(7)))
    print(repr("\t"), repr("\\"), repr("'"))
    print(repr([chr(7), chr(0xE9)]))


def main() -> None:
    zero_padding()
    explicit_alignment()
    braces()
    whitespace_set()
    explicit_space()
    line_boundaries()
    tabs_and_ascii()
    encoding()
    case_mapping()
    folding_and_title()
    classification()
    integers()
    identifiers_and_printing()
    representation()


if __name__ == "__main__":
    main()
