# Reading a missing dict key raises KeyError, so the handler must run.
from typing import Dict


def lookup(k: str) -> str:
    d: Dict[str, str] = {"a": "x", "b": "y"}
    try:
        v = d[k]
    except KeyError:
        v = "none"
    return v


def main():
    for k in ["a", "b", "zz", ""]:
        print(k, lookup(k))


if __name__ == "__main__":
    main()
