# A method that changes a field only through a call (append, or pop with a default) still changes the object.
from typing import Dict, List


class Stack:
    def __init__(self) -> None:
        self.items: List[int] = []
        self.seen: Dict[int, int] = {}

    def push(self, x: int) -> None:
        self.items.append(x)
        self.seen[x] = len(self.items)

    def push_quiet(self, x: int) -> None:
        self.items.append(x)

    def forget(self, x: int) -> None:
        self.seen.pop(x, None)


def main():
    s = Stack()
    s.push(4)
    s.push(5)
    s.push_quiet(6)
    s.forget(4)
    print(s.items)
    print(s.seen)


if __name__ == "__main__":
    main()
