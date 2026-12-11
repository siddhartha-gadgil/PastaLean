# CPython prints "2": a and b are the one list, so b sees the append.
def grow_and_count(a: list[int], b: list[int]) -> int:
    a.append(1)
    return len(b)


def main():
    x = [0]
    print(grow_and_count(x, x))


if __name__ == "__main__":
    main()
