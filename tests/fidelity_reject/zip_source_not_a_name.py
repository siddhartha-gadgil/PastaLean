# The zip source of the mutated element is a plain name, but another source is a call: no write-back form fits.
def stamp(d: dict[str, int], v: int) -> None:
    d["k"] = v


def make_labels() -> list[str]:
    return ["a", "b"]


def main():
    items: list[dict[str, int]] = [{"k": 0}, {"k": 1}]
    for a, e in zip(make_labels(), items):
        stamp(e, 7)
    print(items[0]["k"], items[1]["k"])


if __name__ == "__main__":
    main()
