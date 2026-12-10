# A helper that writes into its argument, called on the second member of the pairs of a zip loop.
def stamp(d: dict[str, int], v: int) -> None:
    d["k"] = v


def main():
    items: list[dict[str, int]] = [{"k": 0}, {"k": 1}]
    labels: list[str] = ["a", "b"]
    for label, e in zip(labels, items):
        stamp(e, 7)
        print(label, e["k"])
    print(items[0]["k"], items[1]["k"])


if __name__ == "__main__":
    main()
