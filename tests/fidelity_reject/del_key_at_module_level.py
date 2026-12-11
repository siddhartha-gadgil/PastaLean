# A module-level `del` of a dict key is refused: the change cannot be stored back.
d = {"a": 1, "b": 2}
del d["a"]


def main():
    print(len(d))


if __name__ == "__main__":
    main()
