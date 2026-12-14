# A dict key written as a negated attribute looks up the negative key.
from typing import Dict


class Box:
    def __init__(self, b: int) -> None:
        self.b = b


def main():
    d: Dict[int, str] = {-3: "minus", 3: "plus"}
    o = Box(3)
    print(d[-o.b])
    print(d[o.b])


if __name__ == "__main__":
    main()
