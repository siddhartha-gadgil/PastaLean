# str.isascii() on one character per row, then on short texts; 1 means ASCII.
def ascii_flag(code: int) -> int:
    s = chr(code)
    if s.isascii():
        return 1
    return 0


def text_flag(text: str) -> int:
    if text.isascii():
        return 1
    return 0


def main():
    codes = [0, 9, 10, 32, 48, 65, 97, 126, 127, 128, 160, 233, 255, 256, 931, 8203, 12354, 20013, 65279, 128512, 1114111]
    for i in range(len(codes)):
        print(codes[i], ascii_flag(codes[i]))
    texts = ["", "abc", "a b", "ab\tc", chr(233) + "abc", "abc" + chr(233), "ab" + chr(233) + "cd", "x" + chr(128), "x" + chr(127), chr(0x4E2D), "A-1_b"]
    for i in range(len(texts)):
        print(i, text_flag(texts[i]))


if __name__ == "__main__":
    main()
