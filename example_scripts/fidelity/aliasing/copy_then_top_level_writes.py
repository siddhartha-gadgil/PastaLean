# Every shallow-copy form, written to at the top level in both directions, with int elements.
def main():
    for n in [3, 5, 8]:
        base = [1, 2, n]
        snap = base.copy()
        snap.append(4)
        base.append(9)
        cut = base[:]
        cut.insert(0, 7)
        conv = list(base)
        conv.pop()
        print(len(base), base[3], snap[2], snap[3], cut[0], cut[1], len(conv), conv[2])


if __name__ == "__main__":
    main()
