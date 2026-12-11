# strip(), lstrip() and rstrip() given " " remove only the space character; given no argument they remove
# every whitespace character. Each answer lists the lengths of text.strip() and text.strip(" "), then the
# same pair for lstrip and for rstrip.
def trimmed_lengths(text: str) -> str:
    strip_pair = str(len(text.strip())) + " " + str(len(text.strip(" ")))
    lstrip_pair = str(len(text.lstrip())) + " " + str(len(text.lstrip(" ")))
    rstrip_pair = str(len(text.rstrip())) + " " + str(len(text.rstrip(" ")))
    return strip_pair + " " + lstrip_pair + " " + rstrip_pair


def padded_lengths(code: int) -> str:
    pad = chr(code)
    return trimmed_lengths(pad + "a" + pad)


def main():
    codes = [12288, 9, 10, 160, 32, 8203, 97]
    for i in range(len(codes)):
        print(codes[i], padded_lengths(codes[i]))
    print(trimmed_lengths("  a  "))
    print(trimmed_lengths(" " + chr(12288) + "a" + chr(12288) + " "))


if __name__ == "__main__":
    main()
