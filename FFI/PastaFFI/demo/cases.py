"""A corpus for differential testing: ordinary Python, run under CPython and as Lean.

Every function here is called with the same arguments on both sides by `run_differential.py`.
The point is coverage of what crosses the boundary, not of what PastaLean can translate: ints,
strings, lists, dicts, sets, tuples, floats, the raising paths, and the functions that write to a
parameter, which are the ones whose Python and Lean shapes differ.
"""


# ---- integers ----

def add(a: int, b: int) -> int:
    return a + b


def floor_div(a: int, b: int) -> int:
    return a // b


def modulo(a: int, b: int) -> int:
    return a % b


def power(a: int, b: int) -> int:
    return a ** b


def abs_val(a: int) -> int:
    if a < 0:
        return -a
    return a


def collatz_steps(n: int) -> int:
    steps = 0
    while n > 1:
        if n % 2 == 0:
            n = n // 2
        else:
            n = 3 * n + 1
        steps = steps + 1
    return steps


# ---- booleans and comparison ----

def between(lo: int, x: int, hi: int) -> bool:
    return lo <= x and x <= hi


def sign(x: int) -> int:
    if x > 0:
        return 1
    if x < 0:
        return -1
    return 0


# ---- strings ----

def repeat(s: str, n: int) -> str:
    out = ""
    i = 0
    while i < n:
        out = out + s
        i = i + 1
    return out


def reverse(s: str) -> str:
    out = ""
    for ch in s:
        out = ch + out
    return out


def count_char(s: str, c: str) -> int:
    total = 0
    for ch in s:
        if ch == c:
            total = total + 1
    return total


def upper_first(s: str) -> str:
    if len(s) == 0:
        return s
    return s[0].upper() + s[1:]


# ---- lists, read only ----

def total(xs: list[int]) -> int:
    acc = 0
    for x in xs:
        acc = acc + x
    return acc


def maximum(xs: list[int]) -> int:
    if len(xs) == 0:
        raise ValueError("empty")
    best = xs[0]
    for x in xs:
        if x > best:
            best = x
    return best


def evens(xs: list[int]) -> list[int]:
    out = []
    for x in xs:
        if x % 2 == 0:
            out.append(x)
    return out


def running_total(xs: list[int]) -> list[int]:
    out = []
    acc = 0
    for x in xs:
        acc = acc + x
        out.append(acc)
    return out


def index_of(xs: list[int], v: int) -> int:
    i = 0
    for x in xs:
        if x == v:
            return i
        i = i + 1
    return -1


def nth(xs: list[int], i: int) -> int:
    return xs[i]


# ---- lists, written to ----

def drain(xs: list[int]) -> int:
    acc = 0
    while len(xs) > 0:
        acc = acc + xs[len(xs) - 1]
        xs.pop()
    return acc


def push_twice(xs: list[int], v: int) -> int:
    xs.append(v)
    xs.append(v)
    return len(xs)


def bump_both(xs: list[int], ys: list[int]) -> int:
    xs.append(1)
    ys.append(2)
    return len(xs) + len(ys)


def clear_and_count(xs: list[int]) -> int:
    n = len(xs)
    while len(xs) > 0:
        xs.pop()
    return n


# ---- dicts ----

def tally(d: dict[int, int]) -> int:
    acc = 0
    for k in d:
        acc = acc + d[k]
    return acc


def lookup(d: dict[int, int], k: int) -> int:
    return d[k]


def insert(d: dict[int, int], k: int, v: int) -> int:
    d[k] = v
    return len(d)


# ---- sets ----

def touch_both(d: dict[int, int], e: dict[int, int]) -> int:
    d[1] = 1
    e[2] = 2
    return len(d) + len(e)


def distinct(xs: list[int]) -> int:
    seen = set()
    for x in xs:
        seen.add(x)
    return len(seen)


# ---- tuples ----

def divmod_pair(a: int, b: int) -> tuple[int, int]:
    return (a // b, a % b)


# ---- floats ----

def average(xs: list[int]) -> float:
    if len(xs) == 0:
        raise ValueError("empty")
    return total(xs) / len(xs)


def scale(x: float, k: float) -> float:
    return x * k


# ---- raising and panicking ----

def head(xs: list[int]) -> int:
    return xs[0]


def checked_div(a: int, b: int) -> int:
    if b == 0:
        raise ZeroDivisionError("division by zero")
    return a // b


def require_positive(n: int) -> int:
    if n <= 0:
        raise ValueError("not positive")
    return n
