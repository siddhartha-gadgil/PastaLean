# title(), capitalize() and swapcase() of one character over a table of code points (ASCII, Latin-1 letters, the
# sharp s, the dotted and dotless I, the Greek sigmas, titlecase digraphs, ligatures, fullwidth letters), of
# short ASCII words, and of two-letter Greek words that end in a capital sigma. Each result is reduced to an
# integer digest of its code points.
def digest(s: str) -> int:
    h = 0
    for c in s:
        h = h * 1000003 + ord(c)
    return h


def titled(code: int) -> int:
    return digest(chr(code).title())


def capitalized(code: int) -> int:
    return digest(chr(code).capitalize())


def swapped(code: int) -> int:
    return digest(chr(code).swapcase())


def word_title(text: str) -> int:
    return digest(text.title())


def word_capitalize(text: str) -> int:
    return digest(text.capitalize())


def word_swapcase(text: str) -> int:
    return digest(text.swapcase())


def main():
    codes = [65, 90, 97, 122, 48, 32, 192, 223, 224, 255, 304, 305, 931, 945, 962, 963, 453, 454, 64257, 65313, 65345]
    for i in range(len(codes)):
        print(codes[i], titled(codes[i]), capitalized(codes[i]), swapped(codes[i]))
    words = ["hello world", "o'neil", "ab1cd", "HELLO wORLD", "x", "", "two  spaces", "3d printer", "mc donald"]
    for i in range(len(words)):
        print(i, word_title(words[i]), word_capitalize(words[i]), word_swapcase(words[i]))
    sigma_words = [chr(913) + chr(931), chr(945) + chr(931)]
    for i in range(len(sigma_words)):
        print(100 + i, word_title(sigma_words[i]), word_capitalize(sigma_words[i]), word_swapcase(sigma_words[i]))


if __name__ == "__main__":
    main()
