# CPython prints "2": b.append(2) changed the list a names before the raise.
def main():
    a = [1]
    b = a
    try:
        b.append(2)
        if len(b) > 1:
            raise ValueError("x")
        a = [0]
    except ValueError:
        print(len(a))


if __name__ == "__main__":
    main()
