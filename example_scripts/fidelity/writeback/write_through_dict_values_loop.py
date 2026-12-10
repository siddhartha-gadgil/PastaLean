# An inline write through the variable of a loop over the values of a dict of dicts.
def main():
    d: dict[str, dict[str, int]] = {}
    d["a"] = {"x": 0}
    d["b"] = {"x": 1}
    d["c"] = {"x": 2}
    for f in d.values():
        f["x"] = f["x"] + 10
    print(len(d))
    print(d["a"]["x"], d["b"]["x"], d["c"]["x"])


if __name__ == "__main__":
    main()
