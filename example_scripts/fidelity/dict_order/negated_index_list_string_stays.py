# A negated index counts from the end of a list and of a string.
def main():
    xs: list[int] = [10, 20, 30, 40]
    s: str = "abcd"
    for i in range(1, 5):
        print(xs[-i], s[-i])
    print(xs[-1], s[-1])
    print(xs[-(1 + 2)], s[-(1 + 2)])


if __name__ == "__main__":
    main()
