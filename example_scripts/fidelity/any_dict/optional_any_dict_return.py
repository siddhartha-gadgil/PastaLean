# A function annotated Optional[Dict[str, Any]], or Dict[str, Any] | None, returns None or a dict.
from typing import Any, Dict, Optional


def find_record(n: int) -> Optional[Dict[str, Any]]:
    if n % 4 == 3:
        return None
    d: Dict[str, Any] = {"name": "n" + str(n), "count": n, "tags": ["t", str(n)], "a": {"b": n + 1}}
    return d


def find_record_union(n: int) -> Dict[str, Any] | None:
    if n % 4 == 3:
        return None
    d: Dict[str, Any] = {"name": "n" + str(n), "count": n, "tags": ["t", str(n)], "a": {"b": n + 1}}
    return d


def size_of(r: Optional[Dict[str, Any]]) -> int:
    if r is not None:
        return len(r)
    return 0


def main():
    for n in range(6):
        r = find_record(n)
        u = find_record_union(n)
        print(n, size_of(r), size_of(u), r is None, u is None)


if __name__ == "__main__":
    main()
