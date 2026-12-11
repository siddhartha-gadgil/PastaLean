# CPython prints "1", "1" and "2": on the third pass `a` is `c`, so the append is seen through `c`.
def main():
    a = [1]
    b = [2]
    c = [3]
    for _ in range(3):
        a.append(0)
        print(len(c))
        a = b
        b = c


if __name__ == "__main__":
    main()
