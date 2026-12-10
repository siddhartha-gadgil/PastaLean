# A helper that subscripts an Any value hits a missing key; the caller's handler must run.
from typing import Any, Dict


def key(q: Any, k: str) -> Any:
    return q[k]


def build_edge(n: int) -> Dict[str, Any]:
    record: Dict[str, Any] = {"version": "2.1.0"}
    return record


def main():
    for n in range(2):
        record = build_edge(n)
        try:
            print(n, len(key(record, "runs")))
        except KeyError:
            print(n, "KeyError")


if __name__ == "__main__":
    main()
