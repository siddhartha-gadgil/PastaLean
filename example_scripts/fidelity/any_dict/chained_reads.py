# Chained subscripts through the values of a Dict[str, Any], two and three levels deep.
from typing import Any, Dict


def read_nested(p: Dict[str, Any]) -> str:
    return str(p["a"]["b"]) + " " + str(p["tags"][0]) + " " + str(p["a"]["c"]["d"])


def main():
    for n in range(4):
        p: Dict[str, Any] = {"tags": ["t", str(n)], "a": {"b": n + 1, "c": {"d": "z" + str(n)}}}
        print(n, read_nested(p))


if __name__ == "__main__":
    main()
