# dict.get on a Dict[str, Any] that stores None: the stored None and an absent key both read as None.
from typing import Any, Dict


def is_unset(d: Dict[str, Any], k: str) -> int:
    if d.get(k) is None:
        return 1
    return 0


def is_unset_with_default(d: Dict[str, Any], k: str) -> int:
    if d.get(k, None) is None:
        return 1
    return 0


def main():
    d: Dict[str, Any] = {"k": None, "m": 3}
    print(is_unset(d, "k"), is_unset(d, "m"), is_unset(d, "zz"))
    print(is_unset_with_default(d, "k"), is_unset_with_default(d, "m"), is_unset_with_default(d, "zz"))
    print(d.get("k", None) is None, d.get("m", None) is None)


if __name__ == "__main__":
    main()
