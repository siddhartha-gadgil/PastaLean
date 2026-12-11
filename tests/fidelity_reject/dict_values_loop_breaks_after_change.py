# A break after a helper changes the value variable of a dict values loop: the change cannot be stored back under its key.
def stamp(d: dict[str, int], v: int) -> None:
    d["k"] = v


def main():
    groups: dict[str, dict[str, int]] = {}
    groups["a"] = {"k": 0}
    groups["b"] = {"k": 1}
    for g in groups.values():
        stamp(g, 7)
        if g["k"] > 5:
            break
    print(groups["a"]["k"], groups["b"]["k"])


if __name__ == "__main__":
    main()
