# A dict display of values of different types is returned under Dict[str, Any] and read back.
from typing import Any, Dict


def make_entry(rid: str, count: int, flag: bool) -> Dict[str, Any]:
    return {"rule": rid, "count": count, "flag": flag}


def entry_rule(entry: Dict[str, Any]) -> str:
    return entry["rule"]


def main():
    rids = ["B101", "x", "A-7", "long rule", "9", "z", "r"]
    for i in range(len(rids)):
        print(i, entry_rule(make_entry(rids[i], i, i % 2 == 0)))


if __name__ == "__main__":
    main()
