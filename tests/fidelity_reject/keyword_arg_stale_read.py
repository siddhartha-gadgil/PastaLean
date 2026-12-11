# CPython prints "2": a and b are one list, so the append is seen through a.
def show(_items: list[int]) -> None:
    print(len(_items))


def main():
    a = [1]
    b = a
    b.append(2)
    show(_items=a)


if __name__ == "__main__":
    main()
