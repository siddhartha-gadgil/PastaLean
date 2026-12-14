# A break can skip the write-back of the element the helper just changed.
def stamp(d: dict[str, int], v: int) -> None:
    d["k"] = v


def main():
    items: list[dict[str, int]] = [{"k": 0}, {"k": 1}, {"k": 2}]
    for e in items:
        stamp(e, 7)
        if e["k"] > 100:
            break
    print(items[0]["k"], items[1]["k"], items[2]["k"])


if __name__ == "__main__":
    main()
