"""String methods whose answer depends on the whitespace set, the line boundaries, or escaping.

`strip` with no argument removes whitespace, while `strip(" ")` removes spaces and nothing else.
`splitlines` breaks at a wider set than `\n`, and `repr` escapes the ASCII control characters.
"""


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


def control_repr() -> None:
    print(repr(chr(7)))
    print(repr("a" + chr(0) + "b"))
    print(repr(chr(0x1B)))
    print(repr(chr(0x7F)))
    print(repr("'" + chr(7)))
    print(repr("\t"), repr("\\"), repr("'"))
    print(len(repr(chr(7))))


def main() -> None:
    whitespace_set()
    explicit_space()
    line_boundaries()
    tabs_and_ascii()
    control_repr()


if __name__ == "__main__":
    main()
