# Unpacking a partition result, and indexing a tuple display built from it, stay exact.
def ends_of_partition(s: str) -> str:
    head, sep, tail = s.partition("-")
    t = (head, sep, tail)
    return t[0] + "|" + t[2]


def main():
    items = ["ab-cd", "plain", "x-y-z", "-lead"]
    for i in range(len(items)):
        print(i, ends_of_partition(items[i]))


if __name__ == "__main__":
    main()
