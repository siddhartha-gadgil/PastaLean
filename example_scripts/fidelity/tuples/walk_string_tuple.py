# Every way of reading a tuple of strings sees each member whole, including the last one.
from typing import List

NAMES = ("RUST_LOG", "HOME", "PATH")


def loop_items() -> List[str]:
    out: List[str] = []
    for item in NAMES:
        out.append(item)
    return out


def as_list() -> List[str]:
    return list(NAMES)


def comprehension() -> List[str]:
    return [x for x in NAMES]


def joined() -> str:
    return ",".join(NAMES)


def numbered() -> List[str]:
    out: List[str] = []
    for i, x in enumerate(NAMES):
        out.append(str(i) + x)
    return out


def backwards() -> List[str]:
    return list(reversed(NAMES))


def extremes() -> str:
    return max(NAMES) + "|" + min(NAMES)


def ends() -> str:
    return NAMES[0] + "|" + NAMES[2] + "|" + NAMES[-1]


def any_equals(w: str) -> bool:
    return any(x == w for x in NAMES)


def is_member(x: str) -> bool:
    return x in NAMES


def unique_sorted() -> List[str]:
    return sorted(set(NAMES))


def unpacked() -> str:
    a, b, c = NAMES
    return a + "|" + b + "|" + c


def main():
    print(loop_items())
    print(as_list())
    print(comprehension())
    print(joined())
    print(numbered())
    print(backwards())
    print(extremes())
    print(ends())
    print(any_equals("PATH"), any_equals("HOME"), any_equals("RUST_LOG"), any_equals("ATH"), any_equals("P"))
    print(is_member("PATH"), is_member("PA"), is_member("P"), is_member("RUST"), is_member("L"), is_member("ZZZ"))
    print(unique_sorted())
    print(unpacked())


if __name__ == "__main__":
    main()
