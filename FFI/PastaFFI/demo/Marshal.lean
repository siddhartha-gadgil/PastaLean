import PastaFFI.Export

/-!
Writing the marshalling instances for a type of your own.

A declaration crosses the boundary when every argument type has an `OfPyLit` instance and the
result type has a `ToPyLit` one. The built-in instances cover the Python-shaped types, so a type
PastaLean never produces needs the two written by hand. They are inverses: `toLit` says what the
Python value looks like, `ofLit` reads that shape back and rejects anything else.

Run it with `load("Marshal.lean", names=["Marshal.midpoint", "Marshal.inBox"])`.
-/

open PastaLean PastaLean.Refute PastaLean.FFI

namespace Marshal

/-- A point, crossing as a Python 2-tuple. -/
structure Point where
  x : Int
  y : Int

instance : ToPyLit Point where
  toLit p := .tuple [.int p.x, .int p.y]

instance : OfPyLit Point where
  ofLit
    | .tuple [a, b] => return ⟨← ofLit a, ← ofLit b⟩
    | l => throw s!"expected a point as a 2-tuple, got {(PyLit.toJson l).compress}"

/-- The midpoint of `p` and `q`, rounded towards zero. -/
def midpoint (p q : Point) : Point := ⟨(p.x + q.x) / 2, (p.y + q.y) / 2⟩

/-- The points of `ps` no further than `r` from the origin along either axis. -/
def inBox (r : Int) (ps : List Point) : List Point :=
  ps.filter fun p => p.x.natAbs ≤ r.natAbs && p.y.natAbs ≤ r.natAbs

/-- Instances compose, so a type built from `Point` needs nothing further. -/
def spread (ps : List Point) : Int × List Point :=
  (ps.length, ps.filter fun p => p.x != p.y)

end Marshal
