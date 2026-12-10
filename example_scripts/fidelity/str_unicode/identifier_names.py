# str.isidentifier() of one character built with chr() and of "x" followed by that character, for a table of
# code points (ASCII letters, digits, underscore and punctuation, controls, Latin-1 letters and symbols,
# Arabic-Indic digits, CJK, Roman numerals, a combining mark, the zero-width space, a private-use character, an
# astral digit, a Greek letter, a Hebrew letter). The answer packs both tests: 10 for the character alone, 1 for
# "x" plus the character.
def identifier_flags(code: int) -> int:
    s = chr(code)
    a = 0
    b = 0
    if s.isidentifier():
        a = 1
    if ("x" + s).isidentifier():
        b = 1
    return a * 10 + b


def main():
    codes = [97, 48, 57, 95, 36, 32, 0, 9, 127, 128, 160, 173, 178, 189, 233, 1635, 2403, 65297, 12295, 20013, 8544, 9312, 8322, 769, 8203, 57344, 120783, 170, 183, 931, 1488]
    for i in range(len(codes)):
        print(codes[i], identifier_flags(codes[i]))


if __name__ == "__main__":
    main()
