# CPython prints "2": `a is not c` holds on two passes and fails on the third, when `a` is `c`.
def main():
    a = [1]
    b = [2]
    c = [3]
    n = 0
    while a is not c:
        a = b
        b = c
        n += 1
    print(n)


if __name__ == "__main__":
    main()
