# A helper that pops from its argument, called on the variable of a for loop over a list of lists.
def take(xs: list[int]) -> None:
    xs.pop()


def main():
    lists: list[list[int]] = [[0, 5], [1, 6]]
    for e in lists:
        take(e)
    print(len(lists[0]), len(lists[1]), sum(lists[0]), sum(lists[1]))


if __name__ == "__main__":
    main()
