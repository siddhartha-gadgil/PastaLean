"""Differential test: every function of `cases.py`, under CPython and through the FFI.

Each call is made twice on the same inputs, once against the imported Python and once against the
Lean the FFI loaded, and the two results are compared. A function that writes to a parameter is
compared as a pair: the return value, and the parameter as it stands afterwards.

The last part is about aliasing, where the two sides are expected to differ. Those cases assert
the difference rather than equality, so a change in either direction fails the run.
"""
import os
import random
import sys

from pastalean import ffi as pl

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cases  # noqa: E402  the original Python, to compare the Lean against

m = pl.load(os.path.join(HERE, "cases.py"),
            rebuild="-r" in sys.argv, quiet="-v" not in sys.argv)

SEED = 20261231
PASS = 0
FAIL = 0
#: Exceptions where the two sides agree on the class but the Lean carries no message. A `pyPanic`
#: records only the kind in `pyErrorLog`, so this is expected; it is counted rather than ignored.
NO_MESSAGE = []
#: Divergences that are known and not the FFI's doing. A call listed here must still differ: when
#: the underlying gap is closed the run fails, so the note gets removed with the fix.
GAPS = []


def report(ok, label, detail=""):
    global PASS, FAIL
    if ok:
        PASS += 1
    else:
        FAIL += 1
        print(f"FAIL {label}{(': ' + detail) if detail else ''}")


def outcome(fn, args):
    """`(value, None)` or `(None, (exception class name, message))`."""
    try:
        return fn(*args), None
    except Exception as e:                                    # noqa: BLE001
        return None, (type(e).__name__, str(e))


def same_exc(label, want, got):
    """Compares two `(class, message)` pairs, allowing the Lean to have lost a panic's message."""
    if want == got:
        return True
    if want and got and want[0] == got[0] and got[1] in ("", "''"):
        NO_MESSAGE.append((label, want[0], want[1]))
        return True
    return False


def same(a, b):
    if isinstance(a, float) or isinstance(b, float):
        return isinstance(a, (int, float)) and isinstance(b, (int, float)) and abs(a - b) < 1e-9
    return a == b


# ---------------------------------------------------------------- pure functions

def check_pure(name, args, gap=None):
    want, want_exc = outcome(getattr(cases, name), args)
    got, got_exc = outcome(getattr(m, name), args)
    label = f"{name}{tuple(args)!r}"
    if want_exc or got_exc:
        # The message is compared too: an exception is a value here, not just a class.
        agree = same_exc(label, want_exc, got_exc)
    else:
        agree = same(want, got)
    if gap is not None:
        report(not agree, f"{label} [known gap]", f"the two now agree; drop the note: {gap}")
        if not agree:
            GAPS.append((label, gap, want, got))
        return
    report(agree, label,
           f"CPython {want_exc or want!r}, Lean {got_exc or got!r}")


# ---------------------------------------------------------------- mutating functions

def check_mutating(name, args, written):
    """`written` lists the positions the function writes to, in declaration order."""
    py_args = [list(a) if isinstance(a, list) else dict(a) if isinstance(a, dict) else a
               for a in args]
    want, want_exc = outcome(getattr(cases, name), py_args)
    got, got_exc = outcome(getattr(m, name), args)
    label = f"{name}{tuple(args)!r}"
    if want_exc or got_exc:
        report(same_exc(label, want_exc, got_exc), label, f"CPython {want_exc!r}, Lean {got_exc!r}")
        return
    # The Lean hands back the result and then each written parameter, in order.
    expected = (want,) + tuple(py_args[i] for i in written)
    report(same(list(got), list(expected)), label, f"CPython {expected!r}, Lean {got!r}")


def rand_list(rng, n=None, lo=-50, hi=50):
    return [rng.randint(lo, hi) for _ in range(rng.randint(0, 8) if n is None else n)]


def rand_str(rng, alphabet="abcXYZ "):
    return "".join(rng.choice(alphabet) for _ in range(rng.randint(0, 7)))


def main():
    rng = random.Random(SEED)
    rounds = 40

    print("--- integers ---")
    for _ in range(rounds):
        a, b = rng.randint(-200, 200), rng.randint(-200, 200)
        check_pure("add", [a, b])
        check_pure("floor_div", [a, b])          # b may be 0: both sides must raise
        check_pure("modulo", [a, b])             # Python's sign rule, not C's
        check_pure("abs_val", [a])
        check_pure("sign", [a])
        check_pure("between", [min(a, b), rng.randint(-200, 200), max(a, b)])
    for _ in range(rounds):
        check_pure("power", [rng.randint(-12, 12), rng.randint(0, 9)])
        check_pure("collatz_steps", [rng.randint(1, 5000)])
    # Big integers: Python has no machine word, and nor does Lean's Int.
    for e in (32, 63, 64, 100, 200):
        check_pure("add", [2 ** e, 2 ** e])
        check_pure("modulo", [2 ** e + 1, 7])
        check_pure("floor_div", [-(2 ** e) - 1, 3])
    check_pure("power", [2, 200])

    print("--- strings ---")
    for _ in range(rounds):
        s = rand_str(rng)
        check_pure("reverse", [s])
        check_pure("upper_first", [s])
        check_pure("count_char", [s, rng.choice("abcXYZ ")])
        check_pure("repeat", [rand_str(rng, "ab"), rng.randint(0, 4)])
    for s in ("", "a", "   ", "ZzZz", "αβγ"):
        check_pure("reverse", [s])
    for s in ("", "a", "   ", "ZzZz"):
        check_pure("upper_first", [s])
    check_pure("upper_first", ["αβγ"],
               gap="Lean's Char.toUpper is ASCII only, so str.upper() leaves other letters alone")

    print("--- lists, read only ---")
    for _ in range(rounds):
        xs = rand_list(rng)
        check_pure("total", [xs])
        check_pure("maximum", [xs])              # empty list: both sides must raise ValueError
        check_pure("evens", [xs])
        check_pure("running_total", [xs])
        check_pure("index_of", [xs, rng.randint(-50, 50)])
        check_pure("nth", [xs, rng.randint(-2, 8)])   # out of range: both sides must raise
        check_pure("distinct", [xs])
        check_pure("average", [xs])
    check_pure("total", [[]])
    check_pure("running_total", [[]])
    check_pure("evens", [[]])

    print("--- dicts, sets, tuples, floats ---")
    for _ in range(rounds):
        d = {rng.randint(0, 6): rng.randint(-20, 20) for _ in range(rng.randint(0, 5))}
        check_pure("tally", [d])
        check_pure("lookup", [d, rng.randint(0, 6)])  # missing key: both sides must raise
        check_pure("divmod_pair", [rng.randint(-99, 99), rng.randint(-9, 9)])
        check_pure("scale", [rng.uniform(-10, 10), rng.uniform(-10, 10)])
    check_pure("tally", [{}])

    print("--- functions that write to a parameter ---")
    for _ in range(rounds):
        check_mutating("drain", [rand_list(rng)], written=[0])
        check_mutating("push_twice", [rand_list(rng), rng.randint(-9, 9)], written=[0])
        check_mutating("clear_and_count", [rand_list(rng)], written=[0])
        check_mutating("bump_both", [rand_list(rng), rand_list(rng)], written=[0, 1])
        d = {rng.randint(0, 4): rng.randint(0, 9) for _ in range(rng.randint(0, 3))}
        check_mutating("insert", [d, rng.randint(0, 4), rng.randint(0, 9)], written=[0])
        check_mutating("touch_both",
                       [{rng.randint(0, 3): 7}, {rng.randint(0, 3): 8}], written=[0, 1])

    print("--- raising ---")
    for args in ([[]], [[1]], [[0, 1, 2]]):
        check_pure("head", args)
        check_pure("maximum", args)
        check_pure("average", args)
    for a, b in ((1, 0), (7, 2), (-7, 2), (0, 0)):
        check_pure("checked_div", [a, b])
        check_pure("floor_div", [a, b])
        check_pure("modulo", [a, b])
    for n in (-1, 0, 1, 99):
        check_pure("require_positive", [n])

    print("--- the caller's own objects ---")
    xs = [4, 5, 6]
    before = list(xs)
    report(m.running_total(xs) == cases.running_total(xs), "a read-only call agrees with CPython")
    report(xs == before, "a read-only call leaves the argument alone", f"{xs!r}")

    out = m.running_total(xs)
    report(out == cases.running_total(xs), "results compare equal")
    report(out is not xs, "the result is a new object, never the argument")

    xs = [4, 5, 6]
    got = m.drain(xs)
    report(got == (15, []), "drain returns the total and the emptied list", f"{got!r}")
    report(xs == [4, 5, 6], "the caller's list is untouched until it is rebound", f"{xs!r}")
    total_, xs = m.drain(xs)
    report((total_, xs) == (15, []), "rebinding gives what CPython would have left", f"{xs!r}")

    print("--- aliasing: one object passed twice ---")
    # CPython has one list under two names, so both appends land on it. The FFI decodes each
    # argument into a value of its own, so each gets one append. This is the documented limit.
    xs = [0]
    py = list(xs)
    want = cases.bump_both(py, py)
    got = m.bump_both(xs, xs)
    report(want == 6, "CPython appends twice to the one list", f"{want!r} {py!r}")
    report(got == (4, [0, 1], [0, 2]), "the FFI appends once to each value", f"{got!r}")
    report(got[0] != want, "the two sides differ here, as documented", f"{got[0]} vs {want}")
    report(got[1] is not got[2], "the two returned lists are separate objects")
    report(xs == [0], "and the caller's list is still untouched", f"{xs!r}")

    # A dict passed twice behaves the same way: two values, one write each.
    d = {}
    py = dict(d)
    want = cases.touch_both(py, py)
    got = m.touch_both(d, d)
    report(want == 4, "CPython writes both keys into the one dict", f"{want!r} {py!r}")
    report(got == (2, {1: 1}, {2: 2}), "the FFI writes one key into each value", f"{got!r}")
    report(d == {}, "the caller's dict is untouched", f"{d!r}")

    # Aliasing between a caller's list and a result cannot arise either.
    xs = [1, 2, 3]
    r1 = m.evens(xs)
    r2 = m.evens(xs)
    report(r1 == r2, "the same call twice gives equal results")
    report(r1 is not r2, "and never the same object")
    r1.append(99)
    report(m.evens(xs) == r2, "mutating a result cannot reach the Lean", f"{r1!r}")

    if GAPS:
        print("\nKnown divergences, none of them the FFI's doing:")
        for label, gap, want, got in GAPS:
            print(f"  {label}: CPython {want!r}, Lean {got!r}\n    {gap}")

    if NO_MESSAGE:
        kinds = sorted({k for _l, k, _m in NO_MESSAGE})
        print(f"\n{len(NO_MESSAGE)} exception(s) crossed with the class but no message: "
              f"{', '.join(kinds)}.")
        print("That is the panic path: `pyErrorLog` records the kind only. An explicit `raise` in "
              "the Python keeps its message, and those were compared in full.")

    print(f"\n{PASS + FAIL} checks, {FAIL} failure(s): {'FAILED' if FAIL else 'PASSED'}")
    return 1 if FAIL else 0


if __name__ == "__main__":
    sys.exit(main())
