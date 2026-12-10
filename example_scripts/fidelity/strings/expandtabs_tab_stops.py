# str.expandtabs() with the default tab size and with 4 and 3; each answer packs three lengths.
def tab_lengths(code: int) -> int:
    t = "a" + chr(code) + "\tb\tcd"
    return len(t.expandtabs()) * 1000 + len(t.expandtabs(4)) * 10 + len(("\t" + t).expandtabs(3))


def main():
    codes = [98, 233, 12354, 769, 128512, 10, 13, 9, 11, 12, 133, 8232]
    for i in range(len(codes)):
        print(codes[i], tab_lengths(codes[i]))


if __name__ == "__main__":
    main()
