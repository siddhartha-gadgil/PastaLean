# Adding to the int variable of an enumerate loop changes a local, not the list.
def main():
    xs: list[int] = [1, 2, 3]
    shifted: list[int] = []
    for i, x in enumerate(xs):
        x += 10
        shifted.append(x + i)
    print(shifted, xs)


if __name__ == "__main__":
    main()
