# A helper that writes into its argument, called on the variable of a for loop over a list of dicts.
def stamp(d: dict[str, int], v: int) -> None:
    d["k"] = v


def main():
    items: list[dict[str, int]] = [{"k": 0}, {"k": 1}, {"k": 2}]
    for e in items:
        stamp(e, 7)
    print(items[0]["k"], items[1]["k"], items[2]["k"])


if __name__ == "__main__":
    main()
