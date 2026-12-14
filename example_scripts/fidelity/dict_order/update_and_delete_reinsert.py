# Updating a key keeps its position; deleting a key and inserting it again moves it to the end.
def main():
    d: dict[str, int] = {}
    d["b"] = 1
    d["a"] = 2
    d["c"] = 3
    d["b"] = 10
    out = []
    for k in d:
        out.append(k + "=" + str(d[k]))
    print(" ".join(out))
    del d["b"]
    d["b"] = 7
    out2 = []
    for k, v in d.items():
        out2.append(k + "=" + str(v))
    print(" ".join(out2))
    print(len(d))


if __name__ == "__main__":
    main()
