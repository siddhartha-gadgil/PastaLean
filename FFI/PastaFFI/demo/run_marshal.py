"""Crossing a type the built-in instances do not cover.

`Marshal.lean` defines a `Point` structure with its own `ToPyLit` and `OfPyLit` instances, so it
crosses as a Python 2-tuple. The expected values are written out here, since the Lean is the only
implementation.
"""
import os
import sys

from pastalean import ffi as pl

HERE = os.path.dirname(os.path.abspath(__file__))
m = pl.load(os.path.join(HERE, "Marshal.lean"),
            names=["Marshal.midpoint", "Marshal.inBox", "Marshal.spread"])

fails = 0


def check(label, got, want):
    global fails
    if got == want:
        print(f"ok   {label} = {got!r}")
    else:
        print(f"FAIL {label} = {got!r}, expected {want!r}")
        fails += 1


check("midpoint((1, 2), (5, 8))", m.midpoint((1, 2), (5, 8)), (3, 5))
check("inBox(3, ...)", m.inBox(3, [(1, 2), (5, 0), (-3, 3)]), [(1, 2), (-3, 3)])
check("spread(...)", m.spread([(1, 1), (2, 3)]), (2, [(2, 3)]))

# A tuple of the wrong length is rejected by `ofLit`, before any Lean runs on it.
try:
    m.midpoint((1, 2, 3), (5, 8))
    print("FAIL a 3-tuple was accepted as a point"); fails += 1
except pl.PastaLeanError as e:
    print(f"ok   wrong shape: {e}")

print(f"\n{'FAILED' if fails else 'PASSED'} ({fails} failure(s))")
sys.exit(1 if fails else 0)
