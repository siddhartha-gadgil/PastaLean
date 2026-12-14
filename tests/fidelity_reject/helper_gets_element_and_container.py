# A helper that changes both the loop element and the list the loop walks: a copy of the element cannot be written back faithfully.
def pin(d: dict[str, int], xs: list[dict[str, int]]) -> None:
    d["k"] = 7
    xs[0] = d


def main():
    items: list[dict[str, int]] = [{"k": 0}, {"k": 1}]
    for e in items:
        pin(e, items)
    print(items[0]["k"], items[1]["k"])


if __name__ == "__main__":
    main()
