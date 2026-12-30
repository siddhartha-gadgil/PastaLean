"""A translated program that imports a library.

Library dispatch is a different path through the transpiler from plain Python, so this checks the
FFI against it: `demo/arrays.py` calls numpy, and its translation calls PastaLean's numpy shims.

The expected values are written out rather than computed, so the check runs without numpy
installed. With numpy present they are also compared against the real thing.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
sys.path.insert(0, HERE)

import nerodia_ffi

m = nerodia_ffi.load(os.path.join(HERE, "arrays.py"), module="pastarrays")

A = [[1.0, 2.0], [3.0, 4.0]]
W = [[2.0, 0.5], [1.0, 0.25]]
CASES = [
    ("dot_product", ([1.0, 2.0, 3.0], [4.0, 5.0, 6.0]), 32.0),
    ("elementwise_mean", (A, W), 1.75),
    ("gram_corner", (A,), 5.0),
    ("gram_corner", ([[3.0, 4.0], [0.0, 1.0]],), 25.0),
    ("identity_trace", (4,), 4.0),
    ("identity_trace", (1,), 1.0),
    ("peak_index", ([2.0, 9.5, 1.0, 9.4],), 1),
    ("first_column", ([[1.0, 2.0], [3.0, 4.0], [5.0, 6.0]],), [1.0, 3.0, 5.0]),
]

try:
    import arrays
except ImportError:
    arrays = None
    print("note: numpy is absent, so only the written-out values are compared")

fails = 0
print(repr(m))
for name, args, want in CASES:
    got = getattr(m, name)(*args)
    ok = got == want
    fails += not ok
    print(f"{'ok  ' if ok else 'FAIL'} {name}{args!r} = {got!r}"
          + ("" if ok else f"  (expected {want!r})"))
    if arrays is not None:
        native = getattr(arrays, name)(*args)
        if not (native == want):
            print(f"FAIL real numpy gives {native!r} for {name}, not {want!r}")
            fails += 1

print(f"\n{'FAILED' if fails else 'PASSED'} ({fails} failure(s))")
sys.exit(1 if fails else 0)
