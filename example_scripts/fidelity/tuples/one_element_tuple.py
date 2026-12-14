# A one-element tuple has length one, is iterated and joined as one member, and tests membership
# by equality.
from typing import List, Tuple

FLAGS = ("--offline-scan",)


def count_flags() -> int:
    n = 0
    for f in FLAGS:
        n += 1
    return n


def joined_flags() -> str:
    return " ".join(FLAGS)


def joined_one(s: str) -> str:
    return " ".join((s,))


def wrapped_length(s: str) -> int:
    t = (s,)
    return len(t)


def collect(s: str) -> List[str]:
    out: List[str] = []
    for c in (s,):
        out.append(c)
    return out


def is_member(s: str, x: str) -> bool:
    t = (s,)
    return x in t


def first_item(s: str) -> str:
    t = (s,)
    return t[0]


def pack(s: str) -> Tuple[str]:
    return (s,)


def size(t: Tuple[str]) -> int:
    return len(t)


def main():
    for s in ["a", "ab", "", "xyz"]:
        print(wrapped_length(s), collect(s), size(pack(s)), first_item(s) == s)
    print(is_member("ab", "a"), is_member("ab", "ab"), is_member("a", "ab"), is_member("", "a"))
    print(count_flags())
    print(joined_flags())
    print("[" + joined_one("--x") + "]", "[" + joined_one("") + "]", "[" + joined_one("ab") + "]")


if __name__ == "__main__":
    main()
