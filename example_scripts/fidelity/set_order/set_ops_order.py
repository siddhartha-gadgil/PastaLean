# Union, difference and intersection build their results in the order CPython inserts the elements.
def main():
    a = {1, 2}
    b = {3, 8}
    print(a | b)
    c = {8, 0, 16, 1}
    d = {16, 5}
    print(c - d)
    e = {3, 1, 2}
    f = {1, 2, 3, 9}
    print(e & f)


if __name__ == "__main__":
    main()
