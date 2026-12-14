# A helper that appends to its argument, called on the variable of a for loop over a list of lists.
def push(xs: list[int], v: int) -> None:
    xs.append(v)


def main():
    lists: list[list[int]] = []
    lists.append([0])
    lists.append([1])
    for e in lists:
        push(e, 7)
    print(len(lists[0]), len(lists[1]), sum(lists[0]), sum(lists[1]))


if __name__ == "__main__":
    main()
