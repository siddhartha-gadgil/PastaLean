# The byte length of a text in UTF-8, and round trips through bytes.
def byte_len(s: str) -> int:
    return len(s.encode("utf-8"))


def main():
    names = ["abc", "", chr(233) * 2, chr(0x20AC), chr(0x1F600), "a" + chr(233), "x" * 5, chr(0x7FF) + chr(0x800)]
    for i in range(len(names)):
        print(i, byte_len(names[i]))
    print(8, len("abc".encode()))
    print(9, "abc".encode("utf-8").decode("utf-8"))
    print(10, chr(0x20AC).encode("utf-8").decode("utf-8") == chr(0x20AC))
    print(11, "ab".encode("ascii").decode("ascii"))
    print(12, len(chr(233).encode("latin-1")))
    print(13, len(chr(233).encode("latin")))


if __name__ == "__main__":
    main()
