# A function annotated to return a dict can return an empty one: `dict()` or `{}`.
def empty_table() -> dict[str, int]:
    return dict()


def empty_braces() -> dict[str, int]:
    return {}


def table_of(pairs: list[tuple[str, int]]) -> dict[str, int]:
    return dict(pairs)


def pick(flag: bool, k: str) -> dict[str, int]:
    if flag:
        return {}
    return {k: 1}


def main():
    t = empty_table()
    u = empty_braces()
    print(len(t), len(u))
    t["a"] = 1
    print(len(t), t["a"])
    v = table_of([("a", 1), ("b", 2), ("a", 5)])
    print(len(v), v["a"], v["b"])
    print(len(pick(True, "z")), len(pick(False, "z")))


if __name__ == "__main__":
    main()
