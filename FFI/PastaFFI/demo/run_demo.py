"""Loading a Python program and a Lean program together.

`calc.py` is ordinary Python: PastaLean translates it, and its runnable declarations are found by
the `'rn` suffix they carry. `Plain.lean` is ordinary Lean with no PastaLean in it, so there is no
suffix to find and its declarations are named instead. Both cross the same way, and both are
published by the one call below.

`Calc.lean` next to `calc.py` is what the translation produces; loading `calc.py` regenerates it.
Passing it instead of `calc.py` skips the translation step and is otherwise the same.
"""
import os
import sys
import warnings

from pastalean import ffi as pl

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import calc  # the original Python, to compare the Lean against

# `Plain.gcd` deliberately clashes with `gcd` in calc.py, so the collision path is covered.
with warnings.catch_warnings(record=True) as caught:
    warnings.simplefilter("always")
    m = pl.load(os.path.join(HERE, "calc.py"),                  # Python, translated now
                os.path.join(HERE, "Plain.lean"),               # Lean, published by name
                names=["Plain.sumSquares", "Plain.spell", "Plain.divisorsOf", "Plain.gcd"])

fails = 0


def check(label, got, want):
    global fails
    ok = got == want
    fails += not ok
    print(f"{'ok  ' if ok else 'FAIL'} {label}: {got!r}" + ("" if ok else f"  (expected {want!r})"))


print(repr(m))
for e in m._names.values():
    print(f"  {e['name']}/{e['arity']}  ({e['qualified']})")

print("--- from calc.py, against CPython ---")
check("factorial(6)", m.factorial(6), calc.factorial(6))
check("gcd(1071, 462)", m.gcd(1071, 462), calc.gcd(1071, 462))
check("count_vowels", m.count_vowels("Hello Pasta"), calc.count_vowels("Hello Pasta"))
check("list_max", m.list_max([3, 9, 2, 7]), calc.list_max([3, 9, 2, 7]))
check("running_total", m.running_total([1, 2, 3, 4]), calc.running_total([1, 2, 3, 4]))
check("tally", m.tally({1: 10, 2: 20, 3: 5}), calc.tally({1: 10, 2: 20, 3: 5}))

# drain mutates in place; Lean returns (result, mutated parameter).
total, drained = m.drain([4, 5, 6])
py_xs = [4, 5, 6]
check("drain total", total, calc.drain(py_xs))
check("drain leftover", drained, py_xs)

print("--- from Plain.lean, no PastaLean involved ---")
check("sumSquares(5)", m.sumSquares(5), 55)
check("spell(2)", m.spell(2), "two")
check("divisorsOf(12, ...)", m.divisorsOf(12, [1, 2, 5, 6, 7, 12]), (4, [1, 2, 6, 12]))
check("docstring carried", m.sumSquares.__doc__, "The sum of the first `n` squares.")

print("--- a name both programs wanted ---")
# The first source listed keeps the short name; the other stays reachable by its full Lean path.
check("the clash was reported", [str(w.message).split(".")[0] for w in caught],
      ["PastaLean"])
check("gcd is calc's", m.gcd(1071, 462), calc.gcd(1071, 462))
check("Plain's is still reachable", m.call("Plain.gcd", 1071, 462), 21)

print("--- raising path ---")
try:
    m.list_max([])
    print("FAIL list_max([]) did not raise"); fails += 1
except ValueError as e:
    check("list_max([]) raises ValueError", str(e), "empty")

print("--- panic path ---")
# A compiled Lean panic returns `default` instead of stopping; the error log is what turns it
# back into an exception, so this is the case that would otherwise be silently wrong.
check("head_of([7, 8])", m.head_of([7, 8]), calc.head_of([7, 8]))
try:
    v = m.head_of([])
    print(f"FAIL head_of([]) returned {v!r} instead of raising"); fails += 1
except IndexError:
    print("ok   head_of([]) raises IndexError")

print("--- errors ---")
for label, call in [("wrong type", lambda: m.factorial("x")),
                    ("wrong arity", lambda: m.gcd(1)),
                    ("unknown name", lambda: m.call("nope", 1))]:
    try:
        call(); print(f"FAIL {label} did not raise"); fails += 1
    except Exception as e:
        print(f"ok   {label}: {type(e).__name__}: {e}")

print(f"\n{'FAILED' if fails else 'PASSED'} ({fails} failure(s))")
sys.exit(1 if fails else 0)
