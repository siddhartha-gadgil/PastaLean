# Membership in a set or a list of strings is equality with an element, as it is for a tuple.
KNOWN = {"strict", "surrogatepass"}


def in_set(x: str) -> bool:
    return x in {"strict", "surrogatepass"}


def in_set_constant(x: str) -> bool:
    return x in KNOWN


def in_list(x: str) -> bool:
    return x in ["strict", "surrogatepass"]


def is_yaml_suffix(s: str) -> bool:
    return s in {".yml", ".yaml"}


def main():
    probes = ["strict", "surrogatepass", "surrogate", "pass", "s", "", "replace"]
    for i in range(len(probes)):
        p = probes[i]
        print(i, in_set(p), in_set_constant(p), in_list(p))
    suffixes = [".yml", ".yaml", ".yam", ".ya", ".y"]
    for i in range(len(suffixes)):
        print(i, is_yaml_suffix(suffixes[i]))


if __name__ == "__main__":
    main()
