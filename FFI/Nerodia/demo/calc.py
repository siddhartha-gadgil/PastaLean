def factorial(n: int) -> int:
    acc = 1
    i = 2
    while i <= n:
        acc = acc * i
        i = i + 1
    return acc


def gcd(a: int, b: int) -> int:
    while b != 0:
        t = b
        b = a % b
        a = t
    return a


def count_vowels(s: str) -> int:
    total = 0
    for ch in s:
        if ch in "aeiouAEIOU":
            total = total + 1
    return total


def list_max(xs: list[int]) -> int:
    if len(xs) == 0:
        raise ValueError("empty")
    best = xs[0]
    for x in xs:
        if x > best:
            best = x
    return best


def running_total(xs: list[int]) -> list[int]:
    out = []
    acc = 0
    for x in xs:
        acc = acc + x
        out.append(acc)
    return out


def tally(d: dict[int, int]) -> int:
    total = 0
    for k in d:
        total = total + d[k]
    return total


def drain(xs: list[int]) -> int:
    total = 0
    while len(xs) > 0:
        total = total + xs[len(xs) - 1]
        xs.pop()
    return total


def head_of(xs: list[int]) -> int:
    return xs[0]
