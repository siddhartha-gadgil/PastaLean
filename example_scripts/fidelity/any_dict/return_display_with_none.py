# A dict display that holds None is returned directly from a function annotated Dict[str, Any].
from typing import Any, Dict


def build(n: int) -> Dict[str, Any]:
    return {"name": "n" + str(n), "count": n, "note": None}


def main():
    for n in range(3):
        d = build(n)
        print(n, len(d), d["name"], d.get("note") is None)


if __name__ == "__main__":
    main()
