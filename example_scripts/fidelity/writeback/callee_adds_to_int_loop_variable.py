# A function that adds to the int variable of a loop over its list parameter changes a local only.
def bump_all(xs: list[int]) -> None:
    for x in xs:
        x += 1


def main():
    xs: list[int] = [1, 2]
    bump_all(xs)
    print(xs)


if __name__ == "__main__":
    main()
