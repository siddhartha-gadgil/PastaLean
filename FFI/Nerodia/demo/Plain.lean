/-!
Ordinary Lean, with no PastaLean in it: nothing here came from a Python source, and no name carries
the `'rn` suffix a translated module's runnable twins have. `#py_export_lean` publishes declarations
by name, so this crosses to Python exactly as a translated program does.

Build it with `python3 pastaffi_build.py demo/calc.py demo/Plain.lean --names Plain.sumSquares ...`.
-/

namespace Plain

/-- The sum of the first `n` squares. -/
def sumSquares (n : Nat) : Nat := (List.range n).foldl (fun a i => a + (i + 1) * (i + 1)) 0

/-- `n` as English, for `n < 4`. -/
def spell (n : Nat) : String :=
  match n with
  | 0 => "zero" | 1 => "one" | 2 => "two" | 3 => "three" | _ => "many"

/-- The entries of `xs` that divide `d`, with how many there were. -/
def divisorsOf (d : Nat) (xs : List Nat) : Nat × List Nat :=
  let hits := xs.filter (fun x => x != 0 && d % x == 0)
  (hits.length, hits)

end Plain

/-- Not exportable: a `Nat → Nat` argument is not a type Nerodia marshals. -/
def Plain.applyTwice (f : Nat → Nat) (n : Nat) : Nat := f (f n)

/-- Deliberately clashes with `gcd` in `calc.py`, to show what a name collision does. -/
def Plain.gcd (a b : Nat) : Nat := Nat.gcd a b
