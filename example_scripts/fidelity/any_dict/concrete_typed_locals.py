# Concrete annotations on locals bound from concrete reads and from literals.
from typing import Dict


def concrete_read(e: Dict[str, int]) -> int:
    c: int = e["q"]
    m: int = 3
    return c + m


def main():
    for n in range(4):
        print(n, concrete_read({"q": n}))


if __name__ == "__main__":
    main()
