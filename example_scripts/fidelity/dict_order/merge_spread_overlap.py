# A ** merge keeps the first position of a repeated key and its last value, whichever side comes first.
def main():
    a = {"x": 1, "k": 2, "y": 3}
    m = {**a, "k": 9}
    out = []
    for k, v in m.items():
        out.append(k + "=" + str(v))
    print(" ".join(out))
    n = {"k": 9, **a}
    out2 = []
    for k, v in n.items():
        out2.append(k + "=" + str(v))
    print(" ".join(out2))


if __name__ == "__main__":
    main()
