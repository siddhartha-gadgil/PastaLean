# Iterating a dict visits the keys in the order they were first inserted.
def first_seen_counts(words: list[str]) -> str:
    counts: dict[str, int] = {}
    for w in words:
        counts[w] = counts.get(w, 0) + 1
    out = []
    for k in counts:
        out.append(k + "=" + str(counts[k]))
    return " ".join(out)


def main():
    print(0, first_seen_counts(["b", "a", "b", "c", "a"]))
    print(1, first_seen_counts(["x"]))
    print(2, first_seen_counts(["z", "y", "z", "x", "y", "z"]))
    print(3, first_seen_counts(["p", "q", "r"]))
    print(4, first_seen_counts(["m", "m", "m"]))
    print(5, first_seen_counts(["k2", "k1", "k2"]))
    print(6, first_seen_counts(["w", "v", "u", "t", "s", "w"]))


if __name__ == "__main__":
    main()
