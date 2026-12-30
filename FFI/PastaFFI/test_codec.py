#!/usr/bin/env python3
"""Checks the PyLit codec without Lean: `python3 test_codec.py`.

Every tag that has a Python counterpart must survive `from_pylit(to_pylit(x)) == x`,
and the decode-only tags (`float`, `rat`, `fn`) must decode exactly.
"""
import math
import sys
import types
from fractions import Fraction

from pastalean.ffi import PastaLeanError, from_pylit, to_pylit

_passed = 0
_failed = 0


def check(label, ok):
    global _passed, _failed
    if ok:
        _passed += 1
        print("pass  %s" % label)
    else:
        _failed += 1
        print("FAIL  %s" % label)


def roundtrip(label, value, same=lambda a, b: a == b):
    try:
        back = from_pylit(to_pylit(value))
    except Exception as e:                      # noqa: BLE001 - report, do not abort
        check(label, False)
        print("        raised %s: %s" % (type(e).__name__, e))
        return
    check(label, same(back, value))
    if not same(back, value):
        print("        got %r, want %r" % (back, value))


roundtrip("int", 42)
roundtrip("big int 2**100", 2 ** 100)
roundtrip("negative int", -7)
roundtrip("bool True", True)
roundtrip("bool False", False)
roundtrip("str", "héllo\n\"quoted\"")
roundtrip("none", None)
roundtrip("float 0.1 exactly", 0.1)
roundtrip("float -2.5", -2.5)
roundtrip("list", [1, "two", None, [3]])
roundtrip("tuple", (1, (2, 3), "x"))
roundtrip("set", {1, 2, 3, "a"})
roundtrip("dict", {"a": 1, 2: [3, 4], (5, 6): None})
roundtrip("nested list of dict of tuple",
          [{"k": (1, [2, {"inner": (3, None)}])}, {}, {(1, 2): {3: [4, 5]}}])

ns = types.SimpleNamespace(x=1, y=[2, 3])
ns.__pasta_cls__ = "Point"
roundtrip("obj", ns)

roundtrip("exc round trips as text",
          IndexError("list index out of range"),
          lambda a, b: type(a) is type(b) and str(a) == str(b))

# bool must not be confused with int in either direction.
check("True encodes as bool, not int", to_pylit(True) == {"bool": True})
check("1 encodes as int, not bool", to_pylit(1) == {"int": 1})
check("decoded True is a bool", isinstance(from_pylit({"bool": True}), bool))
check("decoded 1 is not a bool", not isinstance(from_pylit({"int": 1}), bool))

check("2**100 encodes as a bare JSON integer", to_pylit(2 ** 100) == {"int": 2 ** 100})
check("2**100 decodes without float loss", from_pylit({"int": 2 ** 100}) == 2 ** 100)

check("dyadic {\"float\":[1,3]} is 0.125", from_pylit({"float": [1, 3]}) == 0.125)
check("dyadic {\"float\":[-3,1]} is -1.5", from_pylit({"float": [-3, 1]}) == -1.5)
try:
    tiny = from_pylit({"float": [1, 2000]})
    check("dyadic {\"float\":[1,2000]} does not raise", tiny == 0.0)
except Exception as e:                          # noqa: BLE001
    check("dyadic {\"float\":[1,2000]} does not raise", False)
    print("        raised %s: %s" % (type(e).__name__, e))

check("rat [1,3] decodes to 1/3", from_pylit({"rat": [1, 3]}) == float(Fraction(1, 3)))
check("Fraction encodes as rat", to_pylit(Fraction(3, 4)) == {"rat": [3, 4]})

nan = from_pylit(to_pylit(float("nan")))
check("nan round trips", isinstance(nan, float) and math.isnan(nan))
check("inf round trips", from_pylit(to_pylit(float("inf"))) == float("inf"))
check("-inf round trips", from_pylit(to_pylit(float("-inf"))) == float("-inf"))
check("-0.0 keeps its sign", math.copysign(1.0, from_pylit(to_pylit(-0.0))) == -1.0)

for kind, cls in [("IndexError", IndexError), ("KeyError", KeyError),
                  ("ZeroDivisionError", ZeroDivisionError), ("StopIteration", StopIteration),
                  ("AssertionError", AssertionError)]:
    got = from_pylit({"exc": "%s: boom" % kind})
    check("exc %s maps to %s" % (kind, cls.__name__), type(got) is cls)
check("unknown exc kind becomes PastaLeanError",
      type(from_pylit({"exc": "WeirdError: boom"})) is PastaLeanError)

fn = from_pylit({"fn": {"table": [[{"int": 1}, {"str": "one"}]], "default": {"none": None}}})
check("fn hits its table", fn(1) == "one")
check("fn falls back to its default", fn(9) is None)
fn2 = from_pylit({"fn": {"table": [[{"list": [{"int": 1}]}, {"int": 7}]],
                         "default": {"int": 0}}})
check("fn with an unhashable key scans linearly", fn2([1]) == 7 and fn2([2]) == 0)

try:
    to_pylit(object())
    check("unencodable input raises TypeError", False)
except TypeError as e:
    check("unencodable input raises TypeError naming the type", "object" in str(e))

print("\n%d passed, %d failed" % (_passed, _failed))
sys.exit(1 if _failed else 0)
