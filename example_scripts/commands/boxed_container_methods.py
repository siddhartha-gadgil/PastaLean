# A receiver type inference cannot pin stays boxed, so every container protocol also needs its
# boxed instance. The needle (`2`, `"ll"`) keeps its concrete type at the call site, so the boxed
# instance has to accept it rather than rely on a coercion.
def box(flag: bool):
    if flag:
        return [1, 2, 3, 2]
    return "hello"


def boxed_list() -> int:
    xs = box(True)
    hits = xs.count(2)
    at = xs.index(3)
    xs.remove(2)
    seen = len(xs)
    xs.clear()
    return hits + at + seen + len(xs)


def boxed_str() -> int:
    s = box(False)
    return s.count("l") + s.find("ll") + s.find("z")


def main():
    print(boxed_list())
    print(boxed_str())


if __name__ == "__main__":
    main()
