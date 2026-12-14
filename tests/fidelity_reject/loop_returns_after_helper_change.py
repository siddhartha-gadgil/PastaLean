# A return inside a loop whose helper changes the element: the element would not be stored back before the function returns.
def stamp(d: dict[str, int], v: int) -> None:
    d["k"] = v


def mark_first(items: list[dict[str, int]]) -> None:
    for e in items:
        stamp(e, 7)
        return


def main():
    items: list[dict[str, int]] = [{"k": 0}, {"k": 1}]
    mark_first(items)
    print(items[0]["k"], items[1]["k"])


if __name__ == "__main__":
    main()
