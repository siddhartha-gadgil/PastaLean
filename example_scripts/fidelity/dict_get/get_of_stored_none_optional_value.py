# dict.get on a key that holds None reads as None, the same as an absent key.
from typing import Dict, Optional


def probe(d: Dict[str, Optional[str]], k: str) -> int:
    if d.get(k) is None:
        return 1
    return 0


def probe_int(d: Dict[str, Optional[int]], k: str) -> int:
    if d.get(k) is None:
        return 1
    return 0


def main():
    d: Dict[str, Optional[str]] = {"a": None, "b": "x"}
    print(probe(d, "a"), probe(d, "b"), probe(d, "zz"))
    e: Dict[str, Optional[int]] = {"p": None, "q": 7}
    print(probe_int(e, "p"), probe_int(e, "q"), probe_int(e, "zz"))
    print(d.get("b"))
    print(d.get("zz"))
    print(e.get("q"))


if __name__ == "__main__":
    main()
