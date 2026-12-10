# A dict key written as a negated list element looks up the negative key.
from typing import Dict, List


def main():
    d: Dict[int, str] = {-1: "minus", 1: "plus"}
    xs: List[int] = [1, 2]
    print(d[-xs[0]])
    print(d[xs[0]])


if __name__ == "__main__":
    main()
