# A local with a concrete annotation, bound from a value read out of a Dict[str, Any].
from typing import Any, Dict, List, Optional


def inner_value(p: Dict[str, Any]) -> str:
    inner: Dict[str, Any] = p["a"]
    return str(inner["b"])


def tag_summary(p: Dict[str, Any]) -> str:
    tags: List[str] = p["tags"]
    return str(len(tags)) + ":" + tags[0] + ":" + ",".join(tags)


def has_name(p: Dict[str, Any]) -> str:
    v: Optional[str] = p.get("name")
    return str(v is not None)


def count_is_int(p: Dict[str, Any]) -> str:
    w: Any = p.get("count")
    return str(isinstance(w, int))


def main():
    for n in range(4):
        p: Dict[str, Any] = {"name": "n" + str(n), "count": n, "tags": ["t", str(n)], "a": {"b": n + 1}}
        print(n, inner_value(p), tag_summary(p), has_name(p), count_is_int(p))


if __name__ == "__main__":
    main()
