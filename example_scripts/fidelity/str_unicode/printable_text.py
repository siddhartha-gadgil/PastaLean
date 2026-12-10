# str.isprintable() of one character built with chr() for a table of code points (ASCII letters, digits and
# punctuation, controls, the delete character, C1 controls, the no-break space, the soft hyphen, Latin-1
# symbols, Arabic-Indic digits, CJK, Roman numerals, a combining mark, the zero-width space, a line separator, a
# private-use character, an astral digit), and of three texts: the empty string is printable, a tab is not.
def printable_flag(code: int) -> int:
    s = chr(code)
    if s.isprintable():
        return 1
    return 0


def main():
    codes = [97, 48, 57, 95, 36, 32, 0, 9, 10, 127, 128, 160, 173, 178, 189, 233, 1635, 2403, 65297, 12295, 20013, 8544, 9312, 8322, 769, 8203, 8232, 57344, 120783, 170, 183, 931, 1488]
    for i in range(len(codes)):
        print(codes[i], printable_flag(codes[i]))
    print(100, "".isprintable())
    print(101, "ab c".isprintable())
    print(102, ("a" + chr(9) + "b").isprintable())


if __name__ == "__main__":
    main()
