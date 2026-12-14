# Dict keys() views compare and combine as sets; plain lists keep their list ordering.
def covered(d: dict[str, int], other: dict[str, int]) -> bool:
    return d.keys() <= other.keys()


def main():
    catalog = {"a": 1, "b": 2, "c": 3}
    picks = [{}, {"a": 1}, {"a": 1, "b": 2}, {"x": 1}, {"c": 3, "b": 9}, {"a": 1, "b": 2, "c": 3}, {"d": 4}, {"": 0}]
    for i in range(len(picks)):
        print(i, covered(picks[i], catalog))
    a = {"m": 1, "n": 2}
    b = {"n": 5, "m": 6}
    c = {"m": 1}
    print(a.keys() == b.keys())
    print(a.keys() != b.keys())
    print(c.keys() < a.keys())
    print(a.keys() < b.keys())
    print(a.keys() >= c.keys())
    print(a.keys() > b.keys())
    print(b.keys() > c.keys())
    ka = a.keys()
    kc = c.keys()
    print(kc <= ka)
    print(len(a.keys() & b.keys()))
    print(len(a.keys() | {"z"}))
    print(len(a.keys() - c.keys()))
    print(len(a.keys() ^ c.keys()))
    print("z" in (a.keys() | {"z"}))
    print(a.keys() <= {"m", "n", "z"})
    print([1, 2] <= [1, 3])
    print(["c", "b"] <= ["a", "b", "c"])


if __name__ == "__main__":
    main()
