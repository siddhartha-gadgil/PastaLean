# Functions that walk their list or dict parameter with enumerate, zip or items() and change the elements.
def stamp(d: dict[str, int], v: int) -> None:
    d["k"] = v


def number_all(items: list[dict[str, int]]) -> None:
    for i, e in enumerate(items):
        stamp(e, i + 1)


def pair_up(labels: list[str], items: list[dict[str, int]]) -> None:
    for label, e in zip(labels, items):
        e[label] = len(label)


def widen(groups: dict[str, list[int]]) -> None:
    for key, g in groups.items():
        g.append(len(key))


def main():
    items: list[dict[str, int]] = [{"k": 0}, {"k": 0}]
    number_all(items)
    print(items[0]["k"], items[1]["k"])
    pair_up(["ab", "c"], items)
    print(items[0]["ab"], items[1]["c"])
    groups: dict[str, list[int]] = {}
    groups["x"] = [1]
    groups["yy"] = [2, 3]
    widen(groups)
    print(groups["x"], groups["yy"])


if __name__ == "__main__":
    main()
