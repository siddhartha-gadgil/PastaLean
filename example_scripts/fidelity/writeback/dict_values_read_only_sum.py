# A loop over the values of a dict of dicts that only reads them.
def main():
    d: dict[str, dict[str, int]] = {}
    d["a"] = {"x": 1}
    d["b"] = {"x": 2}
    d["c"] = {"x": 3}
    total = 0
    for f in d.values():
        total += f["x"]
    print(total)


if __name__ == "__main__":
    main()
