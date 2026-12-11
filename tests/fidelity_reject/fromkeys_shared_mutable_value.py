# `dict.fromkeys` with a list value is refused: CPython stores one shared list under every key.
from typing import Dict, List


def main():
    d: Dict[str, List[int]] = dict.fromkeys(["a", "b"], [])
    d["a"].append(1)
    print(d)


if __name__ == "__main__":
    main()
