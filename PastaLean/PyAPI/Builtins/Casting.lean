import PastaLean.Imports
import PastaLean.PyAPI.FloatOps
import PastaLean.PyAPI.Operators
import PastaLean.PyAPI.CommonProtocols.Iterable
import PastaLean.PyAPI.PyPrint
import PastaLean.PyAPI.UnicodeProps

namespace PastaLean

/--
Typeclass for Python-style `int(...)` coercions used by translated code.

This is the total form: an invalid string is a `pyPanic` (`ValueError`, logically `0`), so a program
that never observes the exception still runs. `PyIntCastE` is the raising form.
-/
class PyIntCast (α : Type) where
  pyInt : α → Int

/-- Dispatch Python-style integer coercions. -/
def pyInt {α : Type} [PyIntCast α] (x : α) : Int :=
  PyIntCast.pyInt x

instance : PyIntCast Int where
  pyInt x := x

/-- `int(x)` on an exact-mode real number (a transcendental result). `ℝ` is noncomputable, so this
is `noncomputable` and only lets the program elaborate. -/
noncomputable instance : PyIntCast ℝ where
  pyInt x := if x < 0 then ⌈x⌉ else ⌊x⌋

/-- `int(q)` on an exact-mode rational truncates toward zero like Python (`int(-2.5) = -2`, not
`⌊q⌋ = -3`), computable. -/
instance : PyIntCast Rat where
  pyInt q := if q < 0 then ⌈q⌉ else ⌊q⌋

instance : PyIntCast Nat where
  pyInt x := x

instance : PyIntCast Bool where
  pyInt
    | true => 1
    | false => 0

/-- Whether `int(...)` ignores `c` at its ends: a space, U+0009 to U+000D, or any non-ASCII space.
U+001C to U+001F are spaces for `str.isspace` but not here. -/
private def isIntSpace (c : Char) : Bool :=
  if c.val < 0x80 then c.val == 0x20 || (c.val ≥ 9 && c.val ≤ 13) else pyCharIsSpace c

/-- Drop the leading characters that `int(...)` ignores. -/
private def dropIntSpace : List Char → List Char
  | c :: cs => if isIntSpace c then dropIntSpace cs else c :: cs
  | [] => []

/-- The text of an `int(...)` call without the whitespace around it. -/
private def trimIntSpace (s : String) : String :=
  String.ofList (dropIntSpace (dropIntSpace s.toList).reverse).reverse

/-- Python's `int(s)` literal: surrounding whitespace, an optional sign, decimal digits with single `_`
separators between them. The digits can be from any script (U+0663, an Arabic-Indic three, reads as 3), and each
one is read as its own value. -/
def pyParseIntLiteral? (s : String) : Option Int :=
  let t := trimIntSpace s
  let (neg, body) := match t.front with
    | '-' => (true, (t.drop 1).toString)
    | '+' => (false, (t.drop 1).toString)
    | _ => (false, t)
  let groups := body.splitOn "_"
  if body.isEmpty || groups.any (fun g => g.isEmpty || !g.all pyCharIsDecimal) then none
  else
    let digits : Nat :=
      (String.join groups).toList.foldl (fun (acc : Nat) c => acc * 10 + (pyCharDecimalVal? c).getD 0) 0
    let n : Int := digits
    some (if neg then -n else n)

instance : PyIntCast String where
  pyInt s := match pyParseIntLiteral? s with
    | some n => n
    | none => pyPanic s!"ValueError: invalid literal for int() with base 10: {pyReprString s}"

/-- Python `int(x)` on a float truncates toward zero (e.g. `int(n ** 0.5)`). -/
instance : PyIntCast Float where
  pyInt := pyFloatToInt

/-- The raising form of `PyIntCast`: text that is not an integer literal is an `Except.error` carrying
Python's `ValueError`. A type that only has the total cast forwards to it. Codegen emits it only where
the program can observe the exception. -/
class PyIntCastE (α : Type) where
  pyIntE : α → Except PyException Int

instance (priority := low) {α : Type} [PyIntCast α] : PyIntCastE α where
  pyIntE x := .ok (pyInt x)

instance : PyIntCastE String where
  pyIntE s :=
    match pyParseIntLiteral? s with
    | some n => .ok n
    | none => .error (PyException.Raise "ValueError" s!"invalid literal for int() with base 10: {pyReprString s}")

/-- `int(x)`, raising `ValueError` through the surrounding exception monad. -/
def pyIntE {α : Type} {m : Type → Type} [PyIntCastE α] [Monad m] [MonadExcept PyException m]
    (x : α) : m Int :=
  match PyIntCastE.pyIntE x with
  | .ok v => pure v
  | .error e => throw e

/-- Python `int(s, base)`: parse the string `s` as an integer in `base` (2–36), with an optional
sign and the usual `0x`/`0b`/`0o` prefix for base 16/2/8. Malformed input yields `0`. -/
def pyIntBase (s : String) (base : Int) : Int := Id.run do
  let b := base.toNat
  if b < 2 then return 0
  let mut chars := (trimIntSpace s).toList
  let mut neg := false
  match chars with
  | '-' :: rest => neg := true; chars := rest
  | '+' :: rest => chars := rest
  | _ => pure ()
  match b, chars with
  | 16, '0' :: c :: rest => if c == 'x' || c == 'X' then chars := rest
  | 2,  '0' :: c :: rest => if c == 'b' || c == 'B' then chars := rest
  | 8,  '0' :: c :: rest => if c == 'o' || c == 'O' then chars := rest
  | _, _ => pure ()
  if chars.isEmpty then return 0
  let digit? (c : Char) : Option Nat :=
    match pyCharDecimalVal? c with
    | some d => some d
    | none => if c.isAlpha then some (c.toLower.toNat - 'a'.toNat + 10) else none
  let mut acc : Nat := 0
  for c in chars do
    match digit? c with
    | some d => if d < b then acc := acc * b + d else return 0
    | none => return 0
  return if neg then -(acc : Int) else (acc : Int)

/--
Python-style `str(...)` coercion.

This reuses the printing runtime so values render with the same Python-like surface as
they would inside `print(...)`.
-/
def pyStr {α : Type} [PyPrintable α] (x : α) : String :=
  pyStringify x

/--
Python-style eager `list(...)` coercion.

This currently follows the iterable protocol, so strings become character lists,
lists stay lists, and dictionaries become their key lists.
-/
def pyList {α β : Type} [PyIterable α β] (x : α) : List β :=
  pyIter x

/-- Convert an `Int` to a `Float` (no `Float.ofInt` in core; build from the magnitude). -/
def floatOfInt (x : Int) : Float := pyIntToFloat x

/-- Python widens `int` to `float` implicitly (`xs[i] = 0` into a float list, `f = g[i]` from an int
matrix into a float one). Mirror it so an `Int` value flows into a `Float` slot. Only relevant in
`--approx` (Float) mode; exact mode uses `ℚ`, which already has `IntCast`. -/
instance : Coe Int Float := ⟨floatOfInt⟩
instance : Coe Nat Float := ⟨fun n => pyIntToFloat n⟩

/-- Python's numeric tower bottoms out at `bool ⊆ int` (`True == 1`), which widens on up
(`sum([True, False, True]) == 2`, a `bool` flowing into an int/float/ℚ slot). `int → ℚ`/`float`/`ℝ`
and `ℚ`/`int → ℝ` already come from Mathlib / the `Coe Int Float` above, completing the tower
`bool < int < {float, ℚ} < ℝ`. -/
instance : Coe Bool Int   := ⟨fun b => if b then 1 else 0⟩
instance : Coe Bool Float := ⟨fun b => if b then 1.0 else 0.0⟩
instance : Coe Bool Rat   := ⟨fun b => if b then 1 else 0⟩

/--
Typeclass for Python-style `float(...)` coercions.

Numeric inputs convert directly. Strings recognise the `inf`/`-inf`/`nan` sentinels
(common in competitive programming as comparison bounds); other strings currently fall back
to `0.0` since the runtime has no general float parser yet.
-/
class PyFloatCast (α : Type) where
  pyFloat : α → Float

/-- Dispatch Python-style float coercions. -/
def pyFloat {α : Type} [PyFloatCast α] (x : α) : Float :=
  PyFloatCast.pyFloat x

instance : PyFloatCast Float where pyFloat x := x
-- `@[default_instance]` pins an otherwise-unconstrained `pyFloat x` (e.g. the run twin of
-- `a / b` with untyped params, emitted as `pyFloat a /ₚ b`) to `Int`.
@[default_instance]
instance : PyFloatCast Int where pyFloat x := floatOfInt x
instance : PyFloatCast Nat where pyFloat x := pyIntToFloat x
instance : PyFloatCast Bool where
  pyFloat | true => 1.0 | false => 0.0
-- `float(q)` on a rational (`float(float('inf'))`, or a run twin whose value stayed `ℚ`): its `Float`.
instance : PyFloatCast Rat where pyFloat x := ratToFloatRound x
/-- `10.0 ^ n` built by repeated multiplication (avoids `Nat` overflow for the exponent). -/
private def tenPowNat : Nat → Float
  | 0 => 1.0
  | n + 1 => 10.0 * tenPowNat n

/--
Parse a Python-style decimal float literal: optional sign, integer and/or fractional part,
and an optional `e`/`E` exponent (e.g. `"2.75"`, `"-.5"`, `"1.5e-3"`). Anything unparseable
in a part contributes `0`, matching the forgiving `int(...)` cast above.
-/
private def parseFloatString (s : String) : Float :=
  let t := s.trimAscii.toString
  if t == "inf" || t == "+inf" || t == "Infinity" then (1.0 : Float) / 0.0
  else if t == "-inf" || t == "-Infinity" then (-1.0 : Float) / 0.0
  else if t == "nan" then (0.0 : Float) / 0.0
  else
    let (neg, body) :=
      if t.startsWith "-" then (true, (t.drop 1).toString)
      else if t.startsWith "+" then (false, (t.drop 1).toString)
      else (false, t)
    -- normalise the exponent marker so the split below catches both `e` and `E`
    let lower := body.map (fun c => if c == 'E' then 'e' else c)
    let (mant, exp) :=
      match lower.splitOn "e" with
      | [m] => (m, (0 : Int))
      | [m, e] => (m, ((if e.startsWith "+" then (e.drop 1).toString else e).toInt?).getD 0)
      | _ => (lower, 0)
    let (ip, fp) :=
      match mant.splitOn "." with
      | [i] => (i, "")
      | [i, f] => (i, f)
      | _ => (mant, "")
    let intVal : Nat := ip.toNat?.getD 0
    let fracVal : Nat := fp.toNat?.getD 0
    let base := Float.ofNat intVal + Float.ofNat fracVal / tenPowNat fp.length
    let scale := if exp ≥ 0 then tenPowNat exp.toNat else 1.0 / tenPowNat (-exp).toNat
    let v := base * scale
    if neg then -v else v

instance : PyFloatCast String where
  pyFloat s := pyParseFloat s

/-- The raising form of `PyFloatCast`: text that is not a float literal is an `Except.error` carrying
Python's `ValueError`. A type that only has the total cast forwards to it. -/
class PyFloatCastE (α : Type) where
  pyFloatE : α → Except PyException Float

instance (priority := low) {α : Type} [PyFloatCast α] : PyFloatCastE α where
  pyFloatE x := .ok (pyFloat x)
-- As with `PyFloatCast Int`: an otherwise-unconstrained `pyFloatE x` defaults to `Int`.
@[default_instance]
instance : PyFloatCastE Int where pyFloatE x := .ok (floatOfInt x)

instance : PyFloatCastE String where
  pyFloatE s :=
    match pyParseFloat? s with
    | some r => .ok r
    | none => .error (PyException.Raise "ValueError" s!"could not convert string to float: {pyReprString s}")

/-- `float(x)` in the run twin, raising `ValueError` through the surrounding exception monad. -/
def pyFloatE {α : Type} {m : Type → Type} [PyFloatCastE α] [Monad m] [MonadExcept PyException m]
    (x : α) : m Float :=
  match PyFloatCastE.pyFloatE x with
  | .ok v => pure v
  | .error e => throw e

/-- Python true division `a / b` in the run twin, which always yields a float. Two ints divide
exactly and round once (as CPython does); anything else widens the left operand to `Float` first. -/
class PyTrueDiv (α β : Type) where
  trueDiv : α → β → Float

instance (priority := low) {α β : Type} [PyFloatCast α] [PyHDiv Float β Float] : PyTrueDiv α β where
  trueDiv a b := pyFloat a /ₚ b
-- As with `PyFloatCast Int`: untyped operands (`def divide(a, b): return a / b`) default to `Int`.
@[default_instance]
instance : PyTrueDiv Int Int := ⟨pyIntTrueDiv⟩
instance : PyTrueDiv Int Nat := ⟨fun a b => pyIntTrueDiv a b⟩
instance : PyTrueDiv Nat Int := ⟨fun a b => pyIntTrueDiv a b⟩
instance : PyTrueDiv Nat Nat := ⟨fun a b => pyIntTrueDiv a b⟩
instance : PyTrueDiv Bool Int := ⟨fun a b => pyIntTrueDiv (if a then 1 else 0) b⟩
instance : PyTrueDiv Int Bool := ⟨fun a b => pyIntTrueDiv a (if b then 1 else 0)⟩

/-- Python `a / b` in the run twin. -/
def pyTrueDiv {α β : Type} [PyTrueDiv α β] (a : α) (b : β) : Float := PyTrueDiv.trueDiv a b

/-- Python `a / b` in the run twin, raising `ZeroDivisionError` on a zero divisor. -/
def pyTrueDivE {α β : Type} {m : Type → Type} [PyTrueDiv α β] [PyIsZero β] [PyFloatLike α]
    [PyFloatLike β] [Monad m] [MonadExcept PyException m] (a : α) (b : β) : m Float :=
  if PyIsZero.isZero b then
    throw (PyException.Raise "ZeroDivisionError"
      (if PyFloatLike.isFloat a || PyFloatLike.isFloat b then "float division by zero"
       else "division by zero"))
  else pure (pyTrueDiv a b)

/-! ## Exact-mode `float(...)` → `ℚ`

In the default (exact) numeric mode `float(x)` lowers to `pyRat`, producing an exact rational.
Notably a decimal string parses *exactly* (`float("0.1") = 1/10`), and `int`/`bool`/`Rat` inputs
coerce losslessly. A non-finite string (`float("inf")`) routes through `pyRatNonFinite`, so a
runtime-computed string gives the SAME result as the *literal* `float('inf')`. -/

/-- Exact-mode stand-in for a non-finite float, which `ℚ` cannot represent. `inf`/`-inf` become a
sentinel far outside any competitive value range (so the `ans = -inf; ans = max(ans, …)` /
`best = inf; best = min(best, …)` initializer idiom behaves). `nan` has NO honest `ℚ` value — `0`
would be silently wrong (real `nan` propagates through arithmetic and compares `False` against
everything, itself included), so it **panics loudly** instead; use `--approx` (Float) mode for genuine
NaN semantics. The `inf` sentinel is NOT a true infinity — returning it verbatim still mismatches. -/
def pyRatNonFinite (literal : String) : Rat :=
  let s := literal.toLower
  if s.endsWith "nan" then
    -- `nan` has NO exact-`ℚ` value, and `0` is silently wrong (real `nan` propagates through
    -- arithmetic and compares `False` against everything, including itself — `0` does neither). Fail
    -- loudly rather than lie; use `--approx` (Float) mode for genuine NaN semantics.
    panic! "float('nan') is unrepresentable in exact (ℚ) mode — run with --approx for real NaN"
  else
    let big : Rat := (10 : Rat) ^ (30 : Nat)
    if s.startsWith "-" then -big else big

/-- `ℤ` form of the same sentinel, for an integer DP (`ans = -inf; ans = max(ans, …)` where the
function is annotated `-> int`). Python compares `-inf` against ints happily; Lean needs one type. -/
def pyIntNonFinite (literal : String) : Int :=
  let s := literal.toLower
  if s.endsWith "nan" then
    panic! "float('nan') is unrepresentable in exact (ℤ) mode — run with --approx for real NaN"
  else
    let big : Int := (10 : Int) ^ (30 : Nat)
    if s.startsWith "-" then -big else big

/-- A non-finite float literal takes its type from the slot it lands in, so one `float('inf')`
serves an `ℚ` table and an `ℤ` one. `ℚ` is the default when the context leaves it open. -/
class PyNonFinite (α : Type) where
  nonFinite : String → α

@[default_instance] instance : PyNonFinite Rat where nonFinite := pyRatNonFinite
instance : PyNonFinite Int where nonFinite := pyIntNonFinite
instance : PyNonFinite Float where
  nonFinite s :=
    let t := s.toLower
    if t.endsWith "nan" then 0.0
    else if t.startsWith "-" then -(1.0 / 0.0) else 1.0 / 0.0

/-- Codegen target for a literal `float('inf')` / `float('nan')`. -/
def pyNonFinite {α : Type} [PyNonFinite α] (literal : String) : α :=
  PyNonFinite.nonFinite literal

/-- Typeclass for exact-mode `float(...)` coercions producing `ℚ`. -/
class PyRatCast (α : Type) where
  pyRat : α → Rat

/-- Dispatch exact-mode float coercions to `ℚ`. -/
def pyRat {α : Type} [PyRatCast α] (x : α) : Rat :=
  PyRatCast.pyRat x

instance : PyRatCast Rat where pyRat x := x
instance : PyRatCast Int where pyRat x := (x : Rat)
instance : PyRatCast Nat where pyRat x := (x : Rat)
instance : PyRatCast Bool where
  pyRat | true => 1 | false => 0

/-- `10 ^ n` as a `ℚ` via repeated multiplication. -/
private def tenPowNatRat : Nat → Rat
  | 0 => 1
  | n + 1 => 10 * tenPowNatRat n

/-- Parse a Python-style decimal float literal into an *exact* `ℚ` (sign, integer/fractional
parts, optional `e`/`E` exponent). `inf`/`nan` are not representable in `ℚ` and degrade to `0`. -/
private def parseRatString (s : String) : Rat :=
  let t := s.trimAscii.toString
  let tl := t.toLower
  -- A runtime-computed non-finite string (`float(x)` with `x == "inf"`) must give the SAME result as
  -- the literal `float('inf')`, which lowers to `pyRatNonFinite`. Routing through it keeps them
  -- consistent (and makes `nan` fail loudly there rather than silently becoming `0`).
  if tl == "inf" || tl == "+inf" || tl == "infinity" || tl == "-inf" || tl == "-infinity"
     || tl == "+infinity" || tl == "nan" || tl == "-nan" || tl == "+nan" then pyRatNonFinite t
  else
    let (neg, body) :=
      if t.startsWith "-" then (true, (t.drop 1).toString)
      else if t.startsWith "+" then (false, (t.drop 1).toString)
      else (false, t)
    let lower := body.map (fun c => if c == 'E' then 'e' else c)
    let (mant, exp) :=
      match lower.splitOn "e" with
      | [m] => (m, (0 : Int))
      | [m, e] => (m, ((if e.startsWith "+" then (e.drop 1).toString else e).toInt?).getD 0)
      | _ => (lower, 0)
    let (ip, fp) :=
      match mant.splitOn "." with
      | [i] => (i, "")
      | [i, f] => (i, f)
      | _ => (mant, "")
    let intVal : Nat := ip.toNat?.getD 0
    let fracVal : Nat := fp.toNat?.getD 0
    -- past a double's range the literal is `inf` (the non-finite sentinel) or `0`, as the run twin's
    -- `pyParseFloat` decides; computing `10 ^ exp` exactly there would never finish
    if intVal + fracVal == 0 then 0
    else if exp > 330 then pyRatNonFinite (if neg then "-inf" else "inf")
    else if exp < -(345 + (fp.length : Int)) then 0
    else
    let base : Rat := (intVal : Rat) + (fracVal : Rat) / tenPowNatRat fp.length
    let scale : Rat := if exp ≥ 0 then tenPowNatRat exp.toNat else 1 / tenPowNatRat (-exp).toNat
    let v := base * scale
    if neg then -v else v

/-- Exact-mode `float(s)` on text: `none` exactly where Python (and `pyParseFloat?`) rejects it, else the
exact rational. Underscore separators are dropped first, since `parseRatString` does not read them. -/
def pyParseRat? (s : String) : Option Rat :=
  if (pyParseFloat? s).isSome then
    some (parseRatString (String.ofList (s.toList.filter (· != '_'))))
  else none

instance : PyRatCast String where
  pyRat s :=
    match pyParseRat? s with
    | some q => q
    | none => pyPanic s!"ValueError: could not convert string to float: {pyReprString s}"

/-- The raising form of `PyRatCast`: text that is not a float literal is an `Except.error` carrying
Python's `ValueError`. A type that only has the total cast forwards to it. -/
class PyRatCastE (α : Type) where
  pyRatE : α → Except PyException Rat

instance (priority := low) {α : Type} [PyRatCast α] : PyRatCastE α where
  pyRatE x := .ok (pyRat x)

instance : PyRatCastE String where
  pyRatE s :=
    match pyParseRat? s with
    | some q => .ok q
    | none => .error (PyException.Raise "ValueError" s!"could not convert string to float: {pyReprString s}")

/-- `float(x)` in the exact twin, raising `ValueError` through the surrounding exception monad. -/
def pyRatE {α : Type} {m : Type → Type} [PyRatCastE α] [Monad m] [MonadExcept PyException m]
    (x : α) : m Rat :=
  match PyRatCastE.pyRatE x with
  | .ok v => pure v
  | .error e => throw e

end PastaLean
