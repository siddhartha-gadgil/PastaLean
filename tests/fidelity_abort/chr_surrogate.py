# chr of a surrogate code point: CPython returns a one-character string, but a Lean string cannot hold one, so the
# runtime stops with an error that names the code point. The two lines before the surrogate are printed first.
def code_point(n: int) -> int:
    return ord(chr(n))


def main():
    points = [65, 0xD7FF, 0xD800]
    for i in range(len(points)):
        print(i, code_point(points[i]))


if __name__ == "__main__":
    main()
