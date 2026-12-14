# `del` on a container held in a field, or inside another container, removes the item.
from typing import Dict, List


class Catalog:
    def __init__(self) -> None:
        self.items: Dict[str, int] = {"a": 1, "b": 2, "c": 3}
        self.order: List[int] = [10, 20, 30]

    def drop(self, k: str) -> None:
        del self.items[k]

    def drop_first(self) -> None:
        del self.order[0]


def main():
    c = Catalog()
    c.drop("a")
    print(len(c.items))
    print("a" in c.items)
    c.drop("c")
    print(c.items)
    c.drop_first()
    print(c.order)
    grid: List[List[int]] = [[1, 2, 3], [4, 5, 6]]
    del grid[1][0]
    print(grid)


if __name__ == "__main__":
    main()
