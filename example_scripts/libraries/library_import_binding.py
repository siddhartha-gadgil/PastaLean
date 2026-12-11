"""The same names as `library_name_shadowing.py`, now genuinely imported: the library must win.

Covers all three ways an import binds a name — qualified, `from <lib> import <member>`, and a star
import — so the gate that keeps an unimported name local cannot be tightened into a regression.
"""
import itertools
from collections import Counter, deque
from bisect import insort
from string import *


def main():
    c = Counter([1, 2, 2, 3])
    print(c[2])
    d = deque([1, 2, 3])
    d.append(4)
    print(list(d))
    print(list(itertools.chain([1, 2], [3, 4])))
    xs = [1, 3, 5]
    insort(xs, 4)
    print(xs)
    print(digits)


if __name__ == "__main__":
    main()
