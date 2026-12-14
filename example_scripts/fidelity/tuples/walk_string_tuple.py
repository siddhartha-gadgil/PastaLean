# Every way of reading a tuple of strings sees each member whole, including the last one,
# whether the tuple is a constant, an annotated constant, a parameter or a returned value.
from typing import List, Tuple

NAMES = ("RUST_LOG", "HOME", "PATH")
PASSED: Tuple[str, ...] = ("RUST_LOG", "HOME", "PATH")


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


def loop_annotated() -> List[str]:
    out: List[str] = []
    for item in PASSED:
        out.append(item)
    return out


def loop_param(t: Tuple[str, str, str]) -> List[str]:
    out: List[str] = []
    for item in t:
        out.append(item)
    return out


def three_names(last: str) -> Tuple[str, str, str]:
    return ("alpha", "beta", last)


def loop_result(last: str) -> List[str]:
    out: List[str] = []
    for item in three_names(last):
        out.append(item)
    return out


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
    print(loop_annotated())
    print(loop_param(("RUST_LOG", "HOME", "PATH")), loop_param(("x", "yz", "")))
    print(loop_result("gamma"), loop_result(""), loop_result("x"))


if __name__ == "__main__":
    main()
