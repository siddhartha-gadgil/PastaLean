# A list built with append in loops, then a slice of it passed to a function whose parameter is list[str].
def join_parts(first: str, rest: list[str]) -> str:
    out = first
    for r in rest:
        out = out + "/" + r
    return out


def tail_join(a: list[str], b: list[str]) -> str:
    rel: list[str] = []
    for x in a:
        rel.append("..")
    for y in b:
        rel.append(y)
    if len(rel) == 0:
        return "."
    return join_parts(rel[0], rel[1 : len(rel)])


def main():
    print(tail_join(["x", "y"], ["p", "q", "r"]))
    print(tail_join([], ["p"]))
    print(tail_join([], []))
    print(tail_join(["x"], []))


if __name__ == "__main__":
    main()
