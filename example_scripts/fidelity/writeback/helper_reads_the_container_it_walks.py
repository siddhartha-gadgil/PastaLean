# A helper that writes into the loop element and only reads the list the loop walks.
def label_with_size(d: dict[str, int], xs: list[dict[str, int]]) -> None:
    d["size"] = len(xs)


def main():
    items: list[dict[str, int]] = [{"id": 1}, {"id": 2}]
    for e in items:
        label_with_size(e, items)
    print(items[0]["size"], items[1]["size"], len(items[0]))


if __name__ == "__main__":
    main()
