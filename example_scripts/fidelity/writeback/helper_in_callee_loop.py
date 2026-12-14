# A function that only walks its list parameter and stamps each element through a helper.
def stamp(d: dict[str, int], v: int) -> None:
    d["k"] = v


def stamp_all(items: list[dict[str, int]]) -> None:
    for e in items:
        stamp(e, 7)


def main():
    items: list[dict[str, int]] = [{"k": 0}, {"k": 1}, {"k": 2}]
    stamp_all(items)
    print(items[0]["k"], items[1]["k"], items[2]["k"])


if __name__ == "__main__":
    main()
