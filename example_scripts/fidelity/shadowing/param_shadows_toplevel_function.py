# A parameter named like a top-level function refers to the parameter inside its own function.
def name(p: str) -> str:
    i = p.rfind("/") + 1
    return p[i : len(p)]


def with_name(p: str, name: str) -> str:
    if name == "" or name.find("/") >= 0:
        raise ValueError("Invalid name")
    i = p.rfind("/") + 1
    return p[0:i] + name


def main():
    for p in ["/a/b.txt", "b.txt", "/", "x/y/"]:
        print(name(p), with_name(p, "z.md"))


if __name__ == "__main__":
    main()
