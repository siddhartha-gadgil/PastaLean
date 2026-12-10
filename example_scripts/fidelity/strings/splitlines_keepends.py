# str.splitlines(keepends=True): each part keeps its boundary characters, so the lengths sum
# to the length of the text.
def shape(text: str) -> int:
    parts = text.splitlines(keepends=True)
    first = 0
    total = 0
    if len(parts) > 0:
        first = len(parts[0])
    for p in parts:
        total = total + len(p)
    return len(parts) * 1000 + first * 100 + total


def main():
    codes = [10, 11, 12, 13, 28, 29, 30, 31, 133, 8232, 8233, 8203]
    for i in range(len(codes)):
        print(codes[i], shape("a" + chr(codes[i]) + "b"))
    texts = ["a\r\nb", "a\n\rb", "a\r\n\r\nb", "a\n", "\na", "", "abc"]
    for i in range(len(texts)):
        print(i, shape(texts[i]))


if __name__ == "__main__":
    main()
