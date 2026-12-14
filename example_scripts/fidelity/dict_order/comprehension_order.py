# A dict comprehension keeps its keys in the order the iteration first produces them.
def main():
    words = ["bb", "a", "ccc", "a"]
    d = {w: len(w) for w in words}
    out = []
    for k in d:
        out.append(k)
    print(" ".join(out))
    print(sum(d.values()))


if __name__ == "__main__":
    main()
