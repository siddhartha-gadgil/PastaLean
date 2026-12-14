# A set of strings keeps translating, and its length, membership and sorted iteration still match CPython.
def main():
    s = set(["pear", "apple", "pear"])
    print(len(s))
    print("apple" in s, "kiwi" in s)
    for w in sorted(s):
        print(w)


if __name__ == "__main__":
    main()
