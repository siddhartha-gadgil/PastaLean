# int() of text: ASCII with spaces, a sign and underscores, and the decimal digits of other scripts (Arabic-Indic,
# fullwidth and mathematical digits) alone, next to ASCII digits, between underscores and padded with spaces.
# A vertical tab or a form feed around the digits is ignored like a space.
def main():
    texts = ["8080", " 22 ", "1_000", "+7", "-5"]
    for i in range(len(texts)):
        print(i, int(texts[i]))
    print(5, int(chr(0x663)))
    print(6, int(chr(0x663) + chr(0x663)))
    print(7, int("1" + chr(0x663)))
    print(8, int(chr(0x660)))
    print(9, int(chr(0xFF11) + chr(0xFF12)))
    print(10, int(chr(0x1D7CF)))
    print(11, int(" " + chr(0x663) + " "))
    print(12, int(chr(0x663) + "_" + chr(0x663)))
    print(13, int(chr(0xB) + "5"))
    print(14, int("5" + chr(0xC)))


if __name__ == "__main__":
    main()
