# CPython prints "1 0": equal dicts are still two objects.
def same(a, b):
    return 1 if a is b else 0


def main():
    x = {"k": 1}
    y = {"k": 1}
    print(same(x, x), same(x, y))


if __name__ == "__main__":
    main()
