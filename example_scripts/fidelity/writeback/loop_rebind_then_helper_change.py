# Rebinding the loop variable first, then changing it through a helper, changes only the fresh value.
def stamp(d: dict[str, int], v: int) -> None:
    d["k"] = v


def main():
    items: list[dict[str, int]] = [{"k": 0}, {"k": 1}]
    for e in items:
        e = {"k": 5}
        stamp(e, 7)
        print(e["k"])
    print(items[0]["k"], items[1]["k"])


if __name__ == "__main__":
    main()
