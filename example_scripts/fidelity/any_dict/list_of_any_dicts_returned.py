# Functions annotated with a list of Any-valued dicts, or a dict keyed by Any, that build dicts of ints.
from typing import Any, Dict, List


def rows_of(n: int) -> List[Dict[str, Any]]:
    return [{"a": n, "b": n + 1}]


def keyed_any(n: int) -> Dict[Any, Any]:
    return {"a": n}


def main():
    for n in range(3):
        print(rows_of(n)[0].get("c", 0), rows_of(n)[0].get("b", 0), keyed_any(n).get("a", 5), keyed_any(n).get("z", 5))


if __name__ == "__main__":
    main()
