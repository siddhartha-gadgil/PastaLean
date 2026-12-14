# Iterating a dict gives its keys: writing d[k] in the loop does not change the key k.
def main():
    d = {"a": [1], "b": [2, 3]}
    total = 0
    for k in d:
        d[k].append(0)
        total += len(k)
    print(total, len(d["a"]), len(d["b"]))


if __name__ == "__main__":
    main()
