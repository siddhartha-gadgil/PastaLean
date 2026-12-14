# A dict display that holds None is returned from a function annotated Optional[Dict[str, Any]].
from typing import Any, Dict, Optional


def find_record(n: int) -> Optional[Dict[str, Any]]:
    if n % 3 == 2:
        return None
    return {"name": "n" + str(n), "note": None}


def size_of(r: Optional[Dict[str, Any]]) -> int:
    if r is not None:
        return len(r)
    return 0


def main():
    for n in range(4):
        r = find_record(n)
        print(n, size_of(r), r is None)


if __name__ == "__main__":
    main()
