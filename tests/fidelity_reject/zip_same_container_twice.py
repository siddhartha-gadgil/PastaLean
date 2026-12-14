# Zipping a list with itself and changing one member: both members are one object in CPython, which value semantics cannot model.
def stamp(d: dict[str, int], v: int) -> None:
    d["k"] = v


def main():
    items: list[dict[str, int]] = [{"k": 0}, {"k": 1}]
    for a, b in zip(items, items):
        stamp(b, 7)
    print(items[0]["k"], items[1]["k"])


if __name__ == "__main__":
    main()
