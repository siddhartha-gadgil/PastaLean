# A helper that writes into its argument, called on the variable of a loop over the values of a dict.
def stamp(d: dict[str, int], v: int) -> None:
    d["k"] = v


def main():
    groups: dict[str, dict[str, int]] = {}
    groups["a"] = {"k": 0}
    groups["b"] = {"k": 1}
    for g in groups.values():
        stamp(g, 7)
    print(groups["a"]["k"], groups["b"]["k"])


if __name__ == "__main__":
    main()
