# Parameters annotated as a list of dicts with Any values keep their type, in both spellings.
from typing import Any, Dict, List


def count_key(xs: List[Dict[str, Any]], k: str) -> int:
    n = 0
    for e in xs:
        if k in e:
            n += 1
    return n


def count_key_lower(ys: list[dict[str, Any]], k: str) -> int:
    n = 0
    for e in ys:
        if k in e:
            n += 1
    return n


def head(rows: List[Dict[str, Any]]) -> Dict[str, Any]:
    return rows[0]


def main():
    rows: List[Dict[str, Any]] = [{"key": "a", "value": 1}, {"key": "b"}, {"tag": True, "value": "x"}, {}]
    more: list[dict[str, Any]] = [{"key": 1}, {"key": 2, "value": 3}]
    for k in ["key", "value", "tag", "zz"]:
        print(k, count_key(rows, k), count_key_lower(more, k))
    print(len(head(rows)), len(head(more)))


if __name__ == "__main__":
    main()
