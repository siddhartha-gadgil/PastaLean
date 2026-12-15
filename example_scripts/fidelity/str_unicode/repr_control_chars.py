# repr of a str escapes what CPython escapes: the backslash and the active quote, tab, newline and carriage return
# by their short escapes, other control and non-printing code points below 0x100 as \xNN, non-printing code points
# in the BMP as \uNNNN and above it as \UNNNNNNNN; printable characters stay raw. Each string prints in five forms,
# one line each: repr(s) (r), the f-string conversion !r (f), repr([s]) (l1), repr(["ab" + s, "cd"]) (lm) and
# repr(("ab", s)) (t2). Rows: the code points 0-31, 127, 128-159, 160, 173, 8232, 8233, 65279, 65534 and 65535;
# q0-q3, the strings backslash, apostrophe, double quote and both quotes; x, code points that stay raw or take the
# \u or \U form; y, the quote choice with a control character inside; p, lengths and comparisons of repr(chr(7)).
from typing import List


def print_forms(label: str, s: str) -> None:
    print(label, "r", repr(s))
    print(label, "f", f"{s!r}")
    print(label, "l1", repr([s]))
    print(label, "lm", repr(["ab" + s, "cd"]))
    print(label, "t2", repr(("ab", s)))


def main():
    cps: List[int] = []
    for i in range(32):
        cps.append(i)
    cps.append(127)
    for i in range(128, 160):
        cps.append(i)
    cps.append(160)
    cps.append(173)
    cps.append(8232)
    cps.append(8233)
    cps.append(65279)
    cps.append(65534)
    cps.append(65535)
    for i in range(len(cps)):
        print_forms(str(cps[i]), chr(cps[i]))
    qs: List[str] = ["\\", "'", '"', "'" + '"']
    for i in range(len(qs)):
        print_forms("q" + str(i), qs[i])
    others: List[int] = [65, 233, 256, 20013, 128512, 8203, 12288, 57344, 917505, 983040, 1114111]
    for i in range(len(others)):
        print_forms("x" + str(others[i]), chr(others[i]))
    mixed: List[str] = ["'" + chr(7), '"' + chr(7), "'" + '"' + chr(127)]
    for i in range(len(mixed)):
        print_forms("y" + str(i), mixed[i])
    print("p", 0, len(repr(chr(65))))
    print("p", 1, len(repr(chr(7))))
    print("p", 2, len(repr(chr(7))) == 3)
    print("p", 3, len(repr(chr(7))) == 6)
    print("p", 4, repr(chr(7)) == "'" + chr(7) + "'")
    print("p", 5, repr(chr(7)) == "'\\x07'")
    print("p", 6, len(repr(chr(8232))))
    print("p", 7, len(repr(chr(917505))))


if __name__ == "__main__":
    main()
