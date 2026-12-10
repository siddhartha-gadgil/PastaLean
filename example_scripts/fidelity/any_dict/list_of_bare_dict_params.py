# A parameter annotated as a list of bare dicts keeps a type that accepts any key and value.
from typing import List


def count_key(xs: List[dict], k: str) -> int:
    n = 0
    for e in xs:
        if k in e:
            n += 1
    return n


def main():
    for k in ["key", "value", "tag", "zz"]:
        print(k, count_key([{"key": 1, "value": 2}, {"key": 3}, {"tag": "x"}, {}], k))


if __name__ == "__main__":
    main()
