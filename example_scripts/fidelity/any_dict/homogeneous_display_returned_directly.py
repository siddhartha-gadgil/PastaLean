# A homogeneous dict display returned directly from a function annotated Dict[str, int].
from typing import Dict


def build_counts(n: int) -> Dict[str, int]:
    return {"low": n, "high": n + 10}


def main():
    for n in range(4):
        c = build_counts(n)
        print(n, len(c), c["high"])


if __name__ == "__main__":
    main()
