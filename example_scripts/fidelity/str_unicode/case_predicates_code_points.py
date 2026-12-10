# isalpha(), isalnum() and isdigit() of one character over a table of code points (ASCII letters, digits and
# punctuation, Latin-1 letters and the superscript and fraction characters, the sharp s, the dotted and dotless I,
# the Greek sigmas, Arabic-Indic and Devanagari digits, fullwidth digits, CJK, a combining mark, circled and
# subscript digits, Roman numerals and an astral digit), packed into one integer: 100 for isalpha, 10 for isalnum,
# 1 for isdigit. A second table packs isdecimal (10) and isnumeric (1), whose answers differ from isdigit's.
def flags(code: int) -> int:
    s = chr(code)
    a = 0
    n = 0
    d = 0
    if s.isalpha():
        a = 1
    if s.isalnum():
        n = 1
    if s.isdigit():
        d = 1
    return a * 100 + n * 10 + d


def number_flags(code: int) -> int:
    s = chr(code)
    dec = 0
    num = 0
    if s.isdecimal():
        dec = 1
    if s.isnumeric():
        num = 1
    return dec * 10 + num


def main():
    codes = [97, 90, 48, 57, 32, 95, 45, 233, 170, 181, 178, 179, 185, 188, 223, 304, 305, 931, 962, 1635, 1632, 2403, 65297, 12295, 20013, 769, 9312, 8322, 8551, 120783, 65, 1040, 247]
    for i in range(len(codes)):
        print(codes[i], flags(codes[i]))
    numbers = [97, 48, 57, 95, 36, 32, 0, 9, 127, 128, 160, 173, 178, 189, 233, 1635, 2403, 65297, 12295, 20013, 8544, 9312, 8322, 769, 8203, 57344, 120783, 170, 183, 931, 1488]
    for i in range(len(numbers)):
        print("n", numbers[i], number_flags(numbers[i]))


if __name__ == "__main__":
    main()
