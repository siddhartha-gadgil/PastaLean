# Printing a set of ints lists the elements in the slot order of CPython's hash table.
def main():
    s = {3, 1, 2}
    print(s)
    t = {10, 2, 7}
    print(t)
    u = set([31, 0, 15, 7, 23])
    print(u)
    print(len(u), 15 in u)


if __name__ == "__main__":
    main()
