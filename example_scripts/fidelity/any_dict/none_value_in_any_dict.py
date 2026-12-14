# None as a value in a Dict[str, Any]: built by a display, by item assignment and by a merge.
from typing import Any, Dict


def read(p: Dict[str, Any]) -> str:
    return str(p.get("name"))


def from_display(n: int) -> str:
    d: Dict[str, Any] = {"name": "n" + str(n), "count": n, "tags": ["t", str(n)], "a": {"b": n + 1}, "note": None}
    return read(d)


def from_assignments(n: int) -> str:
    d: Dict[str, Any] = {}
    d["name"] = "n" + str(n)
    d["count"] = n
    d["tags"] = ["t", str(n)]
    d["a"] = {"b": n + 1}
    d["note"] = None
    return read(d)


def from_merge(n: int) -> str:
    a: Dict[str, Any] = {"name": "n" + str(n), "count": n}
    d: Dict[str, Any] = {**a, "tags": ["t", str(n)], "a": {"b": n + 1}, "note": None}
    return read(d)


def note_of(n: int) -> str:
    d: Dict[str, Any] = {"name": "n" + str(n), "note": None}
    return str(d.get("note"))


def main():
    for n in range(4):
        print(n, from_display(n), from_assignments(n), from_merge(n), note_of(n))


if __name__ == "__main__":
    main()
