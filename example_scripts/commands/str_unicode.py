"""String behaviour outside ASCII, against CPython.

Python's `str` is Unicode, so case mapping, classification and `int()` have to answer for every
script, not only for ASCII. A character can map to more than one under `upper()`, and a capital
sigma lowercases differently depending on what surrounds it.
"""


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
    print(repr(chr(0x80)), repr(chr(0xA0)), repr(chr(0xAD)))
    print(repr(chr(0x2028)), repr(chr(0xFEFF)), repr(chr(0xFFFF)))
    print(repr(chr(0xE9)), repr(chr(0x391)))
    print(repr(chr(0xE0001)))
    print(repr([chr(7), chr(0xE9)]))


def main() -> None:
    encoding()
    case_mapping()
    folding_and_title()
    classification()
    integers()
    identifiers_and_printing()
    representation()


if __name__ == "__main__":
    main()
