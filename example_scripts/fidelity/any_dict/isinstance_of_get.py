# isinstance of a dict.get result: true for a present value of that type, false for another type or an absent key.
from typing import Any, Dict


def kinds(p: Dict[str, Any]) -> str:
    return str(isinstance(p.get("name"), str)) + " " + str(isinstance(p.get("count"), str)) + " " + str(isinstance(p.get("zz"), str))


def kinds_typed(q: Dict[str, str]) -> str:
    return str(isinstance(q.get("name"), str)) + " " + str(isinstance(q.get("zz"), str))


def main():
    for n in range(3):
        p: Dict[str, Any] = {"name": "n" + str(n), "count": n}
        q: Dict[str, str] = {"name": "n" + str(n)}
        print(n, kinds(p), kinds_typed(q))


if __name__ == "__main__":
    main()
