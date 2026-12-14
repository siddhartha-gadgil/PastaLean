# A function annotated Optional[Dict[str, str]] returns None or a dict.
from typing import Dict, Optional


def find_text(n: int) -> Optional[Dict[str, str]]:
    if n % 4 == 3:
        return None
    d: Dict[str, str] = {"name": "n" + str(n)}
    return d


def main():
    for n in range(6):
        t = find_text(n)
        print(n, t is None)


if __name__ == "__main__":
    main()
