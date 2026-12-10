# Mutating the variable of a for loop over a list of lists reaches the lists.
def main():
    lists: list[list[int]] = [[1], [2, 3]]
    for ls in lists:
        ls.append(42)
    print(len(lists[0]), len(lists[1]), sum(lists[0]), sum(lists[1]))


if __name__ == "__main__":
    main()
