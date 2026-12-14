# An inline write through the value variable of a loop over the items of a dict of dicts.
def main():
    d: dict[str, dict[str, int]] = {}
    d["a"] = {"x": 0}
    d["bb"] = {"x": 0}
    d["ccc"] = {"x": 0}
    for key, f in d.items():
        f["x"] = len(key)
    print(d["a"]["x"], d["bb"]["x"], d["ccc"]["x"])


if __name__ == "__main__":
    main()
