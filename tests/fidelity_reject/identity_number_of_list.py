# CPython prints "0": a copy is another object, so the two ids differ.
def main():
    xs = [1, 2]
    ys = list(xs)
    print(1 if id(xs) == id(ys) else 0)


if __name__ == "__main__":
    main()
