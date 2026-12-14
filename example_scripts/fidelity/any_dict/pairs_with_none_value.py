# A list of (str, Any) pairs that holds None is read back pair by pair.
from typing import Any, List, Tuple


def describe(n: int) -> str:
    pairs: List[Tuple[str, Any]] = [("name", "n" + str(n)), ("count", n), ("note", None)]
    parts: List[str] = []
    for key, value in pairs:
        if value is None:
            parts.append(key + " is None")
        else:
            parts.append(key + "=" + str(value))
    return ",".join(parts)


def main():
    for n in range(3):
        print(n, describe(n))


if __name__ == "__main__":
    main()
