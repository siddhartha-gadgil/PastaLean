# str.splitlines() boundaries: the result packs number of parts, first and last part lengths,
# and the total length of all parts.
def shape(text: str) -> int:
    parts = text.splitlines()
    first = 0
    last = 0
    total = 0
    if len(parts) > 0:
        first = len(parts[0])
        last = len(parts[len(parts) - 1])
    for p in parts:
        total = total + len(p)
    return len(parts) * 1000 + first * 100 + last * 10 + total


def main():
    codes = [10, 11, 12, 13, 28, 29, 30, 31, 32, 9, 133, 8232, 8233, 8203, 8231, 0, 160]
    for i in range(len(codes)):
        print(codes[i], shape("a" + chr(codes[i]) + "b"))
    texts = ["a\r\nb", "a\n\rb", "a\r\n\r\nb", "a\n", "\na", "", "a" + chr(8232) + chr(8233) + "b", "\r\n", "abc"]
    for i in range(len(texts)):
        print(i, shape(texts[i]))


if __name__ == "__main__":
    main()
