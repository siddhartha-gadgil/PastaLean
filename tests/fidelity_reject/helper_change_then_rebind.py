# A helper changes the loop element and the body then rebinds the variable: the change made before the rebind would be lost.
def stamp(d: dict[str, int], v: int) -> None:
    d["k"] = v


def main():
    items: list[dict[str, int]] = [{"k": 0}, {"k": 1}]
    for e in items:
        stamp(e, 7)
        e = {"k": 5}
    print(items[0]["k"], items[1]["k"])


if __name__ == "__main__":
    main()
