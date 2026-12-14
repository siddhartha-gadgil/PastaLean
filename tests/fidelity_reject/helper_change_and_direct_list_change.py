# A loop whose helper changes the element while the body also changes the list it walks: storing the element back would overwrite that change.
def stamp(d: dict[str, int], v: int) -> None:
    d["k"] = v


def main():
    items: list[dict[str, int]] = [{"k": 0}, {"k": 1}]
    for e in items:
        stamp(e, 7)
        items[0]["k"] += 1
    print(items[0]["k"], items[1]["k"])


if __name__ == "__main__":
    main()
