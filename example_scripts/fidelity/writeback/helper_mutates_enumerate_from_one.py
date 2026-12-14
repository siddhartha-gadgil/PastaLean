# A helper that writes the loop index into the element it is given, in an enumerate loop that counts from one.
def stamp(d: dict[str, int], v: int) -> None:
    d["k"] = v


def main():
    items: list[dict[str, int]] = [{"k": 0}, {"k": 0}, {"k": 0}]
    for i, e in enumerate(items, 1):
        stamp(e, i * 10)
    print(items[0]["k"], items[1]["k"], items[2]["k"])


if __name__ == "__main__":
    main()
