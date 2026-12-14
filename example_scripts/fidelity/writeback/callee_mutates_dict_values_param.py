# A function that walks the values of its dict parameter and writes into each one.
def bump(d: dict[str, dict[str, int]]) -> None:
    for f in d.values():
        f["x"] = f["x"] + 10


def main():
    d: dict[str, dict[str, int]] = {}
    d["a"] = {"x": 0}
    d["b"] = {"x": 1}
    d["c"] = {"x": 2}
    bump(d)
    print(d["a"]["x"], d["b"]["x"], d["c"]["x"])


if __name__ == "__main__":
    main()
