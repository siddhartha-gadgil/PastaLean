# A dict display of mixed values is returned directly from a function annotated Dict[str, Any].
from typing import Any, Dict


def build(n: int) -> Dict[str, Any]:
    return {"name": "n" + str(n), "count": n, "tags": ["t", str(n)], "a": {"b": n + 1}}


def main():
    for n in range(4):
        d = build(n)
        print(n, len(d), d["count"])


if __name__ == "__main__":
    main()
