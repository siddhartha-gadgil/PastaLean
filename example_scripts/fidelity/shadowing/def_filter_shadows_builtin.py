# A user function named filter replaces the builtin, so calls to filter reach the user's definition.
def filter(names: list[str], pat: str) -> list[str]:
    out: list[str] = []
    for n in names:
        if n.startswith(pat):
            out.append(n)
    return out


def main():
    names = ["alpha", "beta", "alpine", "gamma", ""]
    for pat in ["al", "b", "", "z"]:
        print(pat, filter(names, pat))


if __name__ == "__main__":
    main()
