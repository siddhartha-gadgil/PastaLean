# A memo table filled by a chained assignment inside a loop, in a function that takes the table.
def starts_with_a(key: str) -> bool:
    return key.startswith("a")


def count_hits(d: dict[str, bool], keys: list[str]) -> int:
    n = 0
    for k in keys:
        m = d.get(k)
        if m is None:
            m = d[k] = starts_with_a(k)
        if m:
            n += 1
    return n


def main():
    d: dict[str, bool] = {}
    print(count_hits(d, ["abc", "xyz", "abc", "apple"]), len(d))
    print(count_hits(d, ["xyz", "ab"]), len(d))


if __name__ == "__main__":
    main()
