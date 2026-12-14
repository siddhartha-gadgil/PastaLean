# `dict(mapping)` copies a dict; `update` takes a dict, a list of pairs, or keywords; `dict(a=1)` builds from keywords.
# A `Counter` or `defaultdict` is a mapping too, even when its keys are pairs.
from collections import Counter, defaultdict


def bump(d: dict[str, int], k: str) -> dict[str, int]:
    out = dict(d)
    out[k] = out.get(k, 0) + 1
    return out


def main():
    dicts = [{"a": 1}, {}, {"a": 5, "b": 6}, {"z": 0}, {"k": 9}, {"x": 1, "y": 2, "z": 3}, {"a": 0}, {"q": 7}]
    keys = ["a", "a", "b", "z", "new", "y", "a", "q"]
    for i in range(len(dicts)):
        r = bump(dicts[i], keys[i])
        print(i, len(r), sum(r.values()), r[keys[i]])
    d = {"tmp": 5, "limit": 3}
    d.update({"a": 1, "b": 2})
    print(len(d), d["a"], d["b"], d["limit"])
    d.update([("c", 7), ("a", 9)])
    print(len(d), d["a"], d["c"])
    d.update(x=4)
    print(len(d), d["x"])
    f = dict(a=1, b=2)
    print(len(f), f["a"], f["b"])
    g = dict()
    g["only"] = 3
    print(len(g), g["only"])
    tally = dict(Counter("abca"))
    print(sorted(tally.items()))
    seen = defaultdict(int)
    seen[(1, 2)] += 1
    seen[(3, 4)] += 2
    pairs = dict(seen)
    print(sorted(pairs.items()))
    base = {"z": 9}
    base.update(Counter("abca"))
    print(sorted(base.items()))


if __name__ == "__main__":
    main()
