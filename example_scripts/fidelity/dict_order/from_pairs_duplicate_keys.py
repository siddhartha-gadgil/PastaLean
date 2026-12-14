# dict(zip(...)) and dict(list of pairs) keep the first position of a repeated key and its last value.
def main():
    ks = ["b", "a", "b"]
    vs = [1, 2, 3]
    d: dict[str, int] = dict(zip(ks, vs))
    out = []
    for k, v in d.items():
        out.append(k + ":" + str(v))
    print(" ".join(out))
    pairs = [("y", 1), ("x", 2), ("y", 9)]
    e: dict[str, int] = dict(pairs)
    out2 = []
    for k, v in e.items():
        out2.append(k + ":" + str(v))
    print(" ".join(out2))


if __name__ == "__main__":
    main()
