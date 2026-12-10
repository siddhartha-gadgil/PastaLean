# A helper that writes into its argument, called on an element read by index.
def stamp(d: dict[str, int], v: int) -> None:
    d["k"] = v


def main():
    items: list[dict[str, int]] = [{"k": 0}, {"k": 1}]
    stamp(items[1], 7)
    print(items[0]["k"], items[1]["k"])


if __name__ == "__main__":
    main()
