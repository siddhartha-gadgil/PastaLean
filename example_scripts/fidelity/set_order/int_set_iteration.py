# Iterating a set of ints follows the slot order of CPython's hash table.
def distinct_in_set_order(values: list[int]) -> str:
    out = []
    for v in set(values):
        out.append(str(v))
    return ",".join(out)


def main():
    lists = [[3, 1, 2], [10, 2, 7], [5, 5, 5], [8, 0, 16, 1], [100, 3, 50, 7], [9, 17, 1], [4], [31, 0, 15, 7, 23]]
    for i in range(len(lists)):
        print(i, distinct_in_set_order(list(lists[i])))


if __name__ == "__main__":
    main()
