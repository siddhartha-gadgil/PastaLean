# CPython prints "4 4"; a value copy per name prints "3 4".
def main():
    a = [1, 2, 3]
    b = a
    b.append(99)
    print(len(a), len(b))


if __name__ == "__main__":
    main()
