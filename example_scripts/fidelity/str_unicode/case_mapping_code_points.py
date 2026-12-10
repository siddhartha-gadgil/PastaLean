# lower(), upper() and casefold() of one character over a table of code points (ASCII, Latin-1 letters, the
# sharp s, the dotted and dotless I, the Greek sigmas, the Kelvin and ohm signs, titlecase and ligature letters,
# fullwidth and astral letters), and of two-character words for the final-sigma rule. Each result is reduced to
# an integer digest of its code points, so a two-character result differs visibly from a one-character one.
def digest(s: str) -> int:
    h = 0
    for c in s:
        h = h * 1000003 + ord(c)
    return h


def lowered(code: int) -> int:
    return digest(chr(code).lower())


def uppered(code: int) -> int:
    return digest(chr(code).upper())


def folded(code: int) -> int:
    return digest(chr(code).casefold())


def word_lower(a: int, b: int) -> int:
    return digest((chr(a) + chr(b)).lower())


def word_upper(a: int, b: int) -> int:
    return digest((chr(a) + chr(b)).upper())


def word_fold(a: int, b: int) -> int:
    return digest((chr(a) + chr(b)).casefold())


def main():
    codes = [65, 90, 97, 122, 48, 32, 45, 192, 201, 214, 216, 222, 223, 224, 233, 246, 248, 254, 255, 181, 170, 304, 305, 913, 931, 945, 962, 963, 912, 7838, 8486, 8490, 453, 64259, 1040, 1072, 65313, 65345, 66560, 66600]
    for i in range(len(codes)):
        print(codes[i], lowered(codes[i]), uppered(codes[i]), folded(codes[i]))
    firsts = [913, 931, 931, 223, 304, 73, 931, 962, 65, 913]
    seconds = [931, 913, 931, 223, 97, 775, 32, 913, 931, 962]
    for i in range(len(firsts)):
        print(firsts[i], seconds[i], word_lower(firsts[i], seconds[i]), word_upper(firsts[i], seconds[i]), word_fold(firsts[i], seconds[i]))


if __name__ == "__main__":
    main()
