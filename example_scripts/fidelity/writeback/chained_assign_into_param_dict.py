# A chained assignment whose second target is a subscript of a parameter writes into the caller's dict.
def starts_with_a(key: str) -> bool:
    return key.startswith("a")


def check(d: dict[str, bool], k: str) -> bool:
    m = d[k] = starts_with_a(k)
    return m


def main():
    d: dict[str, bool] = {}
    print(check(d, "abc"), len(d), "abc" in d)
    print(check(d, "xyz"), len(d), "xyz" in d)
    print(d.get("abc", False), d.get("xyz", True))


if __name__ == "__main__":
    main()
