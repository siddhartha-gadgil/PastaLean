# A one-element unpack target binds the single item, as a two-element target binds two.
from typing import List


def only_int(xs: List[int]) -> int:
    (a,) = xs
    return a


def only_len(xs: List[str]) -> int:
    [a] = xs
    return len(a)


def rule_positions(n: int) -> List[int]:
    return [n + 2]


def rule_of(n: int) -> int:
    (position,) = rule_positions(n)
    return position


def attach(names: List[str], wanted: str) -> str:
    named: List[str] = [r for r in names if r == wanted]
    (resource,) = named
    return resource


def unwrap_len(s: str) -> int:
    t = (s,)
    (a,) = t
    return len(a)


def pair_sum(xs: List[int]) -> int:
    a, b = xs
    return a + b


def triple_text() -> str:
    names = ("RUST_LOG", "HOME", "PATH")
    a, b, c = names
    return a + "|" + b + "|" + c


def main():
    for n in range(-2, 3):
        print(n, only_int([n]), rule_of(n))
    for s in ["a", "ab", "", "xyz"]:
        print(len(s), only_len([s]), len(attach([s, s + "x"], s)), unwrap_len(s))
    print(pair_sum([3, 4]))
    print(triple_text())


if __name__ == "__main__":
    main()
