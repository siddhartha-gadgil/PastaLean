# A `setdefault` whose default is an existing list is refused: the stored list would be shared.
from typing import Dict, List


def main():
    shared: List[int] = []
    d: Dict[str, List[int]] = {}
    d.setdefault("a", shared).append(1)
    print(shared)


if __name__ == "__main__":
    main()
