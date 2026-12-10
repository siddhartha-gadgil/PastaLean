# Tuples compare lexicographically: the first member that differs decides, for all four orderings.
from typing import List, Tuple

MIN_VERSION = (1, 7, 0)


def triple_ge(v: Tuple[int, int, int]) -> bool:
    return v >= (1, 7, 0)


def triple_le(v: Tuple[int, int, int]) -> bool:
    return (1, 7, 0) <= v


def triple_lt(v: Tuple[int, int, int]) -> bool:
    return v < (1, 7, 0)


def triple_gt(v: Tuple[int, int, int]) -> bool:
    return (1, 7, 0) > v


def meets_minimum(v: Tuple[int, int, int]) -> bool:
    return v >= MIN_VERSION


def triple_eq(v: Tuple[int, int, int]) -> bool:
    return (1, 7, 0) == v


def triple_ne(v: Tuple[int, int, int]) -> bool:
    return v != (1, 7, 0)


def pair_ge(v: Tuple[int, int]) -> bool:
    return v >= (1, 7)


def pair_lt(v: Tuple[int, int]) -> bool:
    return v < (1, 7)


def pair_gt(v: Tuple[int, int]) -> bool:
    return v > (1, 7)


def pair_le(v: Tuple[int, int]) -> bool:
    return v <= (1, 7)


def quad_le(v: Tuple[int, int, int, int]) -> bool:
    return (1, 7, 0, 0) <= v


def words_le(v: Tuple[str, str]) -> bool:
    return ("banana", "mango") <= v


def words_lt(v: Tuple[str, str]) -> bool:
    return v < ("banana", "mango")


def word_number_ge(v: Tuple[str, int]) -> bool:
    return v >= ("m", 5)


def list_le(a: List[int], b: List[int]) -> bool:
    return a <= b


def lowest(xs: List[Tuple[int, int]]) -> Tuple[int, int]:
    return min(xs)


def highest(xs: List[Tuple[int, int]]) -> Tuple[int, int]:
    return max(xs)


def order(xs: List[Tuple[str, int]]) -> List[Tuple[str, int]]:
    return sorted(xs)


def main():
    triples: List[Tuple[int, int, int]] = [(1, 7, 0), (1, 7, 1), (1, 7, -1), (1, 8, 0), (1, 6, 9), (2, 0, 0), (0, 9, 9), (1, 7, 0), (2, 7, 0), (0, 7, 0), (1, 0, 0), (1, 9, 5), (1, 6, 0)]
    for i in range(len(triples)):
        triple = triples[i]
        print(i, triple_ge(triple), triple_le(triple), triple_lt(triple), triple_gt(triple), meets_minimum(triple), triple_eq(triple), triple_ne(triple))
    pairs: List[Tuple[int, int]] = [(1, 7), (1, 8), (1, 6), (2, 0), (0, 9), (1, 0), (3, 0), (2, 9), (0, 0)]
    for i in range(len(pairs)):
        pair = pairs[i]
        print(i, pair_ge(pair), pair_lt(pair), pair_gt(pair), pair_le(pair))
    quads: List[Tuple[int, int, int, int]] = [(1, 7, 0, 0), (1, 7, 0, 1), (1, 7, 0, -1), (1, 7, 1, 0), (1, 6, 9, 9), (2, 0, 0, 0), (0, 9, 9, 9), (1, 8, 0, 0), (1, 7, 1, -5), (3, 0, 0, 0)]
    for i in range(len(quads)):
        print(i, quad_le(quads[i]))
    words: List[Tuple[str, str]] = [("apple", "zebra"), ("banana", "mango"), ("banana", "apple"), ("banana", "zebra"), ("cherry", "apple"), ("apple", "apple"), ("aaa", "zzz")]
    for i in range(len(words)):
        print(i, words_le(words[i]), words_lt(words[i]))
    mixed: List[Tuple[str, int]] = [("a", 9), ("m", 5), ("m", 4), ("m", 6), ("z", 0), ("a", 0), ("b", 99)]
    for i in range(len(mixed)):
        print(i, word_number_ge(mixed[i]))
    lists: List[List[int]] = [[], [0], [0, 1], [0, 1, 2], [0, 2], [1], [1, 0], [0, 1, 2, 3]]
    for i in range(len(lists)):
        row = ""
        for j in range(len(lists)):
            row += str(list_le(lists[i], lists[j]))[0]
        print(i, row)
    ranked: List[Tuple[int, int]] = [(2, 1), (1, 9), (1, 2), (3, 0), (2, 0)]
    low = lowest(ranked)
    high = highest(ranked)
    print(low[0], low[1], high[0], high[1])
    names: List[Tuple[str, int]] = [("pear", 2), ("apple", 9), ("apple", 2), ("zebra", 0), ("pear", 1)]
    for t in order(names):
        print(t[0], t[1])


if __name__ == "__main__":
    main()
