# A method that returns a value and also changes a field keeps both effects.
from typing import List


class Inbox:
    def __init__(self) -> None:
        self.items: List[int] = []

    def add(self, x: int) -> None:
        self.items.append(x)

    def take(self) -> int:
        return self.items.pop()


def main():
    box = Inbox()
    box.add(5)
    box.add(1)
    box.add(3)
    first = box.take()
    second = box.take()
    print(first)
    print(second)
    print(len(box.items))


if __name__ == "__main__":
    main()
