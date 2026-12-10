# str.strip() on text padded with one character per row: the characters CPython treats as
# whitespace, then controls it does not strip.
def trimmed_len(code: int) -> int:
    pad = chr(code)
    text = pad + "ref" + pad
    return len(text.strip())


def main():
    codes = [9, 10, 11, 12, 13, 28, 29, 30, 31, 32, 133, 160, 5760, 8192, 8193, 8194, 8195, 8196, 8197, 8198, 8199, 8200, 8201, 8202, 8232, 8233, 8239, 8287, 12288, 8203, 65279, 6158, 97, 45, 0, 127, 173, 8204, 8205, 8288]
    for i in range(len(codes)):
        print(codes[i], trimmed_len(codes[i]))


if __name__ == "__main__":
    main()
