"""`product` / `combinations` / `permutations`, bare and qualified.

Each result combination is a sequence that is INDEXED, not unpacked as a pair, so both spellings
must agree on the element shape.
"""
import itertools
from itertools import product


def main():
    for p in product([1, 2], [10, 20]):
        print(p[0] + p[1])
    for q in itertools.product([3, 4], [100]):
        print(q[0] + q[1])
    for c in itertools.combinations([1, 2, 3], 2):
        print(c[0] * c[1])
    for r in itertools.permutations([1, 2], 2):
        print(r[0] - r[1])


if __name__ == "__main__":
    main()
