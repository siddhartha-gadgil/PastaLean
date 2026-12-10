# ord(chr(n)) is n for code points on both sides of the surrogate range and at the ends of the code space.
def code_point(n: int) -> int:
    return ord(chr(n))


def main():
    points = [0, 65, 0xD7FF, 0xE000, 0xFFFD, 0x10FFFF]
    for i in range(len(points)):
        print(i, code_point(points[i]))


if __name__ == "__main__":
    main()
