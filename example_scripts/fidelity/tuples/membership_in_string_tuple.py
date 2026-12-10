# Membership in a tuple of strings is equality with one of its members, never a substring test.
PAIR = ("strict", "surrogatepass")
FIRST = "strict"
SECOND = "surrogatepass"


def in_pair(x: str) -> bool:
    return x in ("strict", "surrogatepass")


def in_pair_reversed(x: str) -> bool:
    return x in ("surrogatepass", "strict")


def not_in_pair(x: str) -> bool:
    return x not in ("strict", "surrogatepass")


def in_named_pair(x: str) -> bool:
    return x in (FIRST, SECOND)


def in_constant_pair(x: str) -> bool:
    return x in PAIR


def in_triple(x: str) -> bool:
    return x in ("a", "bc", "def")


def main():
    probes = ["strict", "surrogatepass", "surrogate", "pass", "s", "", "replace"]
    for i in range(len(probes)):
        p = probes[i]
        print(i, in_pair(p), in_pair_reversed(p), not_in_pair(p), in_named_pair(p), in_constant_pair(p))
    members = ["a", "bc", "def", "de", "d", "", "x"]
    for i in range(len(members)):
        print(i, in_triple(members[i]))


if __name__ == "__main__":
    main()
