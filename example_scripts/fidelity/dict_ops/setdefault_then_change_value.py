# `d.setdefault(key, fresh).method(...)` stores the fresh container under the key, then changes it.
from typing import Dict, List, Set


def group(words: List[str]) -> Dict[str, List[str]]:
    out: Dict[str, List[str]] = {}
    for w in words:
        out.setdefault(w[0], []).append(w)
    return out


def main():
    g = group(["apple", "avocado", "banana", "blueberry", "cherry"])
    print(g)
    seen: Dict[int, Set[int]] = {}
    seen.setdefault(1, set()).add(5)
    seen.setdefault(1, set()).add(6)
    seen.setdefault(2, set()).add(7)
    print(sorted(seen[1]))
    print(len(seen))
    nested: Dict[str, Dict[str, int]] = {}
    nested.setdefault("a", {})["x"] = 1
    nested.setdefault("a", {})["y"] = 2
    print(nested)


if __name__ == "__main__":
    main()
