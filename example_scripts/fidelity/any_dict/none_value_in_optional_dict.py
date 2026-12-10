# None as a value in a Dict[str, Optional[str]] stays an optional value.
from typing import Dict, Optional


def build(n: int) -> Dict[str, Optional[str]]:
    d: Dict[str, Optional[str]] = {"a": None, "b": "x" + str(n)}
    return d


def main():
    for n in range(3):
        d = build(n)
        print(n, len(d), d["a"], d["b"])


if __name__ == "__main__":
    main()
