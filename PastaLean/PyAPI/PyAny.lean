import PastaLean.PyAPI.PyPrint
import PastaLean.PyAPI.CommonProtocols.Truthy
import PastaLean.PyAPI.CommonProtocols.Bool
import PastaLean.PyAPI.CommonProtocols.GetItem
import PastaLean.PyAPI.CommonProtocols.SetItem
import PastaLean.PyAPI.CommonProtocols.Length
import PastaLean.PyAPI.CommonProtocols.Iterable
import PastaLean.PyAPI.CommonProtocols.IsNone
import PastaLean.PyAPI.Operators
import PastaLean.PyAPI.Builtins.Casting
import PastaLean.PyAPI.Builtins.Math
import PastaLean.PyAPI.Builtins.Functional
import PastaLean.PyAPI.Strings
import PastaLean.PyAPI.Lists
import PastaLean.PyAPI.Sets
import PastaLean.PyAPI.CommonProtocols.Membership
import PastaLean.PyAPI.CommonProtocols.Count
import PastaLean.PyAPI.CommonProtocols.Clear
import PastaLean.PyAPI.CommonProtocols.Remove
import PastaLean.PyAPI.CommonProtocols.Update
import PastaLean.PyAPI.CommonProtocols.Find
import PastaLean.PyAPI.CommonProtocols.Index
import PastaLean.PyAPI.CommonProtocols.Sorting
import PastaLean.PyAPI.Dicts

/-!
# `PyAny` — the dynamic-value fallback

When type inference cannot give a value a single Lean type — a variable that is an `int` on one path
and a `str` on another, a function that returns different types per branch — the value is boxed as a
`PyAny`. Every Python value maps into `PyAny`, so a boxed slot always type-checks; the cost is
that a boxed value is not provable (it is not a commutative ring), which is why boxing is a last
resort the code generator warns about.

Boxing is automatic at the boundary: a `CoeTail` instance means `return 1` and `return "neg"` in the
same function both coerce to `PyAny` with no explicit wrapper.
-/

namespace PastaLean

/-- A boxed Python value: whatever a slot could not be given a single static type. -/
inductive PyAny where
  | int   (n : Int)
  | bool  (b : Bool)
  | str   (s : String)
  | float (q : Rat)
  | list  (xs : List PyAny)
  /-- A Python `dict`: key/value pairs in insertion order, keys distinct. -/
  | dict  (kvs : List (PyAny × PyAny))
  /-- A Python `tuple`. Structurally a list, but a separate arm because it prints `(1, 2)`, not
  `[1, 2]`, and is never equal to the list with the same elements. -/
  | tuple (xs : List PyAny)
  /-- A Python `set`: distinct elements in insertion order, matching `PySet`'s representation. -/
  | set   (xs : List PyAny)
  /-- A user class instance: the class name and its fields in declaration order. -/
  | obj   (cls : String) (fields : List (String × PyAny))
  | none
  deriving Repr

/-- The canonical empty/default boxed value. Used to initialize a hoisted `let mut` binding for a
variable Python assigns only inside a block (`if`/`try`) — Lean has no such leak-out, so codegen
pre-declares the variable before the block. `none` (Python `None`) is the honest empty; it does not
faithfully model `UnboundLocalError`, which the linter flags separately. -/
def emptyPyAny : PyAny := .none

/- Structural decidable equality on the boxed value (`=`), distinct from the numeric `BEq` below
(`==`, which makes `5 == 5.0` true). `deriving DecidableEq` fails on the nested `List PyAny`, so this
is a hand-written *mutual* recursion over `PyAny` and `List PyAny`. It lets a boxed comparison against a
literal — `s = PyAny.str ""` — resolve when `s` could not be un-boxed to a concrete type. -/
mutual
def PyAny.decEq : (a b : PyAny) → Decidable (a = b)
  | .int x,   .int y   => if h : x = y then .isTrue (by subst h; rfl) else .isFalse (by intro he; injection he; exact h ‹_›)
  | .bool x,  .bool y  => if h : x = y then .isTrue (by subst h; rfl) else .isFalse (by intro he; injection he; exact h ‹_›)
  | .str x,   .str y   => if h : x = y then .isTrue (by subst h; rfl) else .isFalse (by intro he; injection he; exact h ‹_›)
  | .float x, .float y => if h : x = y then .isTrue (by subst h; rfl) else .isFalse (by intro he; injection he; exact h ‹_›)
  | .none,    .none    => .isTrue rfl
  | .list x,  .list y  => match PyAny.decEqList x y with
      | .isTrue h  => .isTrue (by subst h; rfl)
      | .isFalse h => .isFalse (by intro he; injection he; exact h ‹_›)
  | .dict x,  .dict y  => match PyAny.decEqPairs x y with
      | .isTrue h  => .isTrue (by subst h; rfl)
      | .isFalse h => .isFalse (by intro he; injection he; exact h ‹_›)
  | .tuple x, .tuple y => match PyAny.decEqList x y with
      | .isTrue h  => .isTrue (by subst h; rfl)
      | .isFalse h => .isFalse (by intro he; injection he; exact h ‹_›)
  | .set x,   .set y   => match PyAny.decEqList x y with
      | .isTrue h  => .isTrue (by subst h; rfl)
      | .isFalse h => .isFalse (by intro he; injection he; exact h ‹_›)
  | .obj c x, .obj d y =>
      if hc : c = d then
        match PyAny.decEqFields x y with
        | .isTrue h  => .isTrue (by subst hc; subst h; rfl)
        | .isFalse h => .isFalse (by intro he; injection he with _ hb; exact h hb)
      else .isFalse (by intro he; injection he with ha _; exact hc ha)
  | .int _,.bool _ | .int _,.str _ | .int _,.float _ | .int _,.list _ | .int _,.dict _
  | .int _,.tuple _ | .int _,.set _ | .int _,.obj _ _ | .int _,.none | .bool _,.int _
  | .bool _,.str _ | .bool _,.float _ | .bool _,.list _ | .bool _,.dict _ | .bool _,.tuple _
  | .bool _,.set _ | .bool _,.obj _ _ | .bool _,.none | .str _,.int _ | .str _,.bool _
  | .str _,.float _ | .str _,.list _ | .str _,.dict _ | .str _,.tuple _ | .str _,.set _
  | .str _,.obj _ _ | .str _,.none | .float _,.int _ | .float _,.bool _ | .float _,.str _
  | .float _,.list _ | .float _,.dict _ | .float _,.tuple _ | .float _,.set _ | .float _,.obj _ _
  | .float _,.none | .list _,.int _ | .list _,.bool _ | .list _,.str _ | .list _,.float _
  | .list _,.dict _ | .list _,.tuple _ | .list _,.set _ | .list _,.obj _ _ | .list _,.none
  | .dict _,.int _ | .dict _,.bool _ | .dict _,.str _ | .dict _,.float _ | .dict _,.list _
  | .dict _,.tuple _ | .dict _,.set _ | .dict _,.obj _ _ | .dict _,.none | .tuple _,.int _
  | .tuple _,.bool _ | .tuple _,.str _ | .tuple _,.float _ | .tuple _,.list _ | .tuple _,.dict _
  | .tuple _,.set _ | .tuple _,.obj _ _ | .tuple _,.none | .set _,.int _ | .set _,.bool _
  | .set _,.str _ | .set _,.float _ | .set _,.list _ | .set _,.dict _ | .set _,.tuple _
  | .set _,.obj _ _ | .set _,.none | .obj _ _,.int _ | .obj _ _,.bool _ | .obj _ _,.str _
  | .obj _ _,.float _ | .obj _ _,.list _ | .obj _ _,.dict _ | .obj _ _,.tuple _ | .obj _ _,.set _
  | .obj _ _,.none | .none,.int _ | .none,.bool _ | .none,.str _ | .none,.float _
  | .none,.list _ | .none,.dict _ | .none,.tuple _ | .none,.set _ | .none,.obj _ _ =>
      .isFalse (by intro h; injection h)
def PyAny.decEqList : (a b : List PyAny) → Decidable (a = b)
  | [], []       => .isTrue rfl
  | [], _::_     => .isFalse (by intro h; injection h)
  | _::_, []     => .isFalse (by intro h; injection h)
  | x::xs, y::ys => match PyAny.decEq x y, PyAny.decEqList xs ys with
      | .isTrue h1, .isTrue h2 => .isTrue (by subst h1; subst h2; rfl)
      | .isFalse h1, _         => .isFalse (by intro he; injection he with a b; exact h1 a)
      | _, .isFalse h2         => .isFalse (by intro he; injection he with a b; exact h2 b)
def PyAny.decEqFields : (a b : List (String × PyAny)) → Decidable (a = b)
  | [], []       => .isTrue rfl
  | [], _::_     => .isFalse (by intro h; injection h)
  | _::_, []     => .isFalse (by intro h; injection h)
  | (k, v)::xs, (k', v')::ys =>
      if hk : k = k' then
        match PyAny.decEq v v', PyAny.decEqFields xs ys with
        | .isTrue h2, .isTrue h3 => .isTrue (by subst hk; subst h2; subst h3; rfl)
        | .isFalse h2, _ => .isFalse (by intro he; injection he with a _; injection a; exact h2 ‹_›)
        | _, .isFalse h3 => .isFalse (by intro he; injection he with _ b; exact h3 b)
      else .isFalse (by intro he; injection he with a _; injection a; exact hk ‹_›)
def PyAny.decEqPairs : (a b : List (PyAny × PyAny)) → Decidable (a = b)
  | [], []       => .isTrue rfl
  | [], _::_     => .isFalse (by intro h; injection h)
  | _::_, []     => .isFalse (by intro h; injection h)
  | (k, v)::xs, (k', v')::ys => match PyAny.decEq k k', PyAny.decEq v v', PyAny.decEqPairs xs ys with
      | .isTrue h1, .isTrue h2, .isTrue h3 => .isTrue (by subst h1; subst h2; subst h3; rfl)
      | .isFalse h1, _, _ => .isFalse (by intro he; injection he with a b; injection a; exact h1 ‹_›)
      | _, .isFalse h2, _ => .isFalse (by intro he; injection he with a b; injection a; exact h2 ‹_›)
      | _, _, .isFalse h3 => .isFalse (by intro he; injection he with a b; exact h3 b)
end
instance : DecidableEq PyAny := PyAny.decEq

/-- Default a `PyAny` to `emptyPyAny` (Python `None`), not `int 0` (the derived first-constructor
default), so a hoisted dynamic binding reads as "unset" rather than a spurious zero. -/
instance : Inhabited PyAny := ⟨emptyPyAny⟩

namespace PyAny

/-- Python `str()` of a boxed value; `repr` is the form shown *inside* a container (strings quoted). -/
partial def toStr (repr : Bool) : PyAny → String
  | .int n   => toString n
  | .bool b  => if b then "True" else "False"
  | .str s   => if repr then pyReprString s else s
  | .float q => pyFloatRepr (Rat.toFloat q)
  | .none    => "None"
  | .list xs => "[" ++ String.intercalate ", " (xs.map (toStr true)) ++ "]"
  | .dict kvs => "{" ++ String.intercalate ", " (kvs.map fun (k, v) => toStr true k ++ ": " ++ toStr true v) ++ "}"
  -- A 1-tuple prints its trailing comma (`(1,)`); the empty set is `set()`, as `{}` is the dict.
  | .tuple xs => match xs with
      | [x] => "(" ++ toStr true x ++ ",)"
      | _   => "(" ++ String.intercalate ", " (xs.map (toStr true)) ++ ")"
  | .set xs => match xs with
      | [] => "set()"
      | _  => "{" ++ String.intercalate ", " (xs.map (toStr true)) ++ "}"
  -- CPython prints `<__main__.C object at 0x...>`; the address is unreproducible, so record the
  -- gap rather than print a plausible lie.
  | .obj c _ => pyPanic s!"TypeError: repr of a boxed {c} instance is not modelled"

end PyAny

/-- Box a value of a known type into `PyAny`. -/
class PyToValue (α : Type) where
  toValue : α → PyAny

export PyToValue (toValue)

instance : PyToValue PyAny where toValue := id
instance : PyToValue Int     where toValue := .int
instance : PyToValue Nat     where toValue n := .int n
instance : PyToValue Bool    where toValue := .bool
instance : PyToValue String  where toValue := .str
instance : PyToValue Char    where toValue c := .str (String.singleton c)
instance : PyToValue Rat     where toValue := .float
-- `Float` is the run-twin's `float`; box it via its exact rational value, since `PyAny.float`
-- carries a `Rat`. It is the one tower type whose boxing is not the identity on its payload.
/-- A `Float`'s value in a `PyAny` slot: exact when finite; `±inf` as the exact twin's non-finite
sentinel (`f.toRat0` would make `inf` a falsy `0`). -/
def floatToPyRat (f : Float) : Rat :=
  if f.isInf then pyRatNonFinite (if f > 0 then "inf" else "-inf") else f.toRat0

instance : PyToValue Float   where toValue f := .float (floatToPyRat f)
instance : PyToValue Unit    where toValue _ := .none
instance {α : Type} [PyToValue α] : PyToValue (List α)   where toValue xs := .list (xs.map toValue)
instance {α : Type} [PyToValue α] : PyToValue (Option α) where
  toValue | some x => toValue x | none => .none
instance {α β : Type} [PyToValue α] [PyToValue β] : PyToValue (α × β) where
  toValue p := .tuple [toValue p.1, toValue p.2]
/-- Flat 3- and 4-tuples. Lean's `×` is right-nested, so `(a, b, c)` is literally `(a, (b, c))` and
these instances cannot be told apart from a Python tuple whose last element is itself a tuple:
`(1, (2, 3))` boxes as the flat `(1, 2, 3)`. Flat tuples are the common case by a wide margin, so
they win; the nested-tuple divergence is recorded in `TODO.md`. -/
instance {α β γ : Type} [PyToValue α] [PyToValue β] [PyToValue γ] : PyToValue (α × β × γ) where
  toValue p := .tuple [toValue p.1, toValue p.2.1, toValue p.2.2]
instance {α β γ δ : Type} [PyToValue α] [PyToValue β] [PyToValue γ] [PyToValue δ] :
    PyToValue (α × β × γ × δ) where
  toValue p := .tuple [toValue p.1, toValue p.2.1, toValue p.2.2.1, toValue p.2.2.2]
/-- A `Std.HashMap` boxes in its own iteration order (it does not record insertion order). -/
instance {κ ν : Type} [BEq κ] [Hashable κ] [PyToValue κ] [PyToValue ν] : PyToValue (Std.HashMap κ ν) where
  toValue m := .dict (m.toList.map fun (k, v) => (toValue k, toValue v))
/-- A `PySet` boxes in its Python-visible insertion order. -/
instance {α : Type} [BEq α] [Hashable α] [PyToValue α] : PyToValue (PySet α) where
  toValue s := .set (s.toList.map toValue)

/-- `bool(x)` for any value with Python truthiness (`bool(json.loads(s))`, `bool(re.match(…))`). -/
instance (priority := low) {α : Type} [PyTruthy α] : PyBool α := ⟨PyTruthy.truthy⟩

/-- `x is True` / `x is False`: identity with a bool singleton, so the int `1` is not `True`. Only a
`bool` (or a boxed one) can be either singleton; every other type answers `false`. -/
class PyIsBool (α : Type) where
  isBool : α → Bool → Bool

instance (priority := low) {α : Type} : PyIsBool α := ⟨fun _ _ => false⟩
instance : PyIsBool Bool := ⟨fun x b => x == b⟩
instance : PyIsBool PyAny := ⟨fun x b => match x with | .bool v => v == b | _ => false⟩

def pyIsBool {α : Type} [PyIsBool α] (x : α) (b : Bool) : Bool := PyIsBool.isBool x b

@[simp] theorem pyIsBool_bool (x b : Bool) : pyIsBool x b = (x == b) := rfl

/-- Automatic boxing at a boundary: a branch of a known type coerces to `PyAny`, so the two arms
of `if c then 1 else "neg"` unify at `PyAny` with no explicit wrapper. Concrete source types only —
a generic `CoeTail α PyAny` has no synthesization order (the source `α` is unconstrained). -/
instance : CoeTail Int PyAny    where coe := .int
instance : CoeTail Nat PyAny    where coe n := .int n
instance : CoeTail Bool PyAny   where coe := .bool
instance : CoeTail Float PyAny  where coe f := .float (floatToPyRat f)
instance : CoeTail String PyAny where coe := .str
instance : CoeTail Char PyAny   where coe c := .str (String.singleton c)
instance : CoeTail Rat PyAny    where coe := .float
instance : CoeTail (List PyAny) PyAny where coe := .list
instance : CoeTail (List Int) PyAny     where coe xs := .list (xs.map .int)
instance : CoeTail (List String) PyAny  where coe xs := .list (xs.map .str)
-- Containers box elementwise; `CoeHead` (source an input) so the element type is known when searching.
instance (priority := low) {α : Type} [PyToValue α] : CoeHead (List α) PyAny := ⟨toValue⟩
instance {α : Type} [PyToValue α] : CoeHead (Option α) PyAny := ⟨toValue⟩
instance {κ ν : Type} [BEq κ] [Hashable κ] [PyToValue κ] [PyToValue ν] : CoeHead (Std.HashMap κ ν) PyAny := ⟨toValue⟩
instance (priority := low) {α β : Type} [PyToValue α] [PyToValue β] : CoeHead (α × β) PyAny := ⟨toValue⟩
-- One per arity, and AFTER the pair: this instance resolves `PyToValue` with its own binders, so a
-- pair-shaped coercion would pin the 2-element boxing for a 3- or 4-tuple too.
instance (priority := low) {α β γ : Type} [PyToValue α] [PyToValue β] [PyToValue γ] :
    CoeHead (α × β × γ) PyAny := ⟨toValue⟩
instance (priority := low) {α β γ δ : Type} [PyToValue α] [PyToValue β] [PyToValue γ] [PyToValue δ] :
    CoeHead (α × β × γ × δ) PyAny := ⟨toValue⟩
instance {α : Type} [BEq α] [Hashable α] [PyToValue α] : CoeHead (PySet α) PyAny := ⟨toValue⟩

-- Element-wise boxing INTO a dynamic list (`List α → List PyAny`, not `→ PyAny`): lets a `List PyAny`
-- slot accept a concrete list — the Option-A case where a var reassigned at conflicting element types
-- is typed `List PyAny`, so `l = list(str(x))` (List String) and `l = list(map(int, l))` (List Int)
-- coerce here. Enumerated by element type for the same reason as the scalar coes above (a generic
-- `CoeTail (List α) (List PyAny)` has no synthesization order).
instance : CoeTail (List Int) (List PyAny)    where coe xs := xs.map .int
instance : CoeTail (List Nat) (List PyAny)    where coe xs := xs.map (.int ·)
-- Int/Nat element list widening into a rational/float list (numeric tower `int ⊂ ℚ`/`Float`): a
-- function mixing `list[int]` and `list[float]` returns ascribes the codomain to `List ℚ`/`List Float`,
-- and the `list[int]` returns coerce here (Tri: `return [1]` into a `List ℚ` codomain).
instance : CoeTail (List Int) (List Rat)   where coe xs := xs.map (· : Int → Rat)
instance : CoeTail (List Nat) (List Rat)   where coe xs := xs.map (· : Nat → Rat)
instance : CoeTail (List Int) (List Float) where coe xs := xs.map Float.ofInt
instance : CoeTail (List Nat) (List Float) where coe xs := xs.map Float.ofNat
instance : CoeTail (List String) (List PyAny) where coe xs := xs.map .str
instance : CoeTail (List Bool) (List PyAny)   where coe xs := xs.map .bool
instance : CoeTail (List Float) (List PyAny)  where coe xs := xs.map (.float <| floatToPyRat ·)
instance : CoeTail (List Rat) (List PyAny)    where coe xs := xs.map .float

-- Numerals are polymorphic via `OfNat`, not coercion, so a bare `0`/`5` in a boxed position needs
-- these (codegen usually emits typed literals like `(0 : Int)`, which coerce, but not always).
instance (n : Nat) : OfNat PyAny n where ofNat := .int n
instance : Neg PyAny where neg | .int n => .int (-n) | .float q => .float (-q) | v => v

/-! ### Dynamic arithmetic — dispatch on the runtime tag

This is what makes a boxed polymorphic function like `def add(a, b): return a + b` run at *both* `int`
and `str`: `a +ₚ b` is one definition that inspects the constructors at runtime. Same-type operands
combine as Python does (`int+int`, `str++str`, `list++list`); numeric operands promote to `float`;
`bool` counts as `0`/`1`. A genuine mismatch (`1 + "a"`) yields `none` rather than raising — a soft
failure that keeps the operation total. -/

namespace PyAny

def asNum : PyAny → Option (Sum Int Rat)
  | .int n => some (.inl n)
  | .bool b => some (.inl (if b then 1 else 0))
  | .float q => some (.inr q)
  | _ => .none

/-- Apply integer/rational ops to two numeric boxes, promoting to `float` if either is a float. -/
def numBinop (fi : Int → Int → Int) (fq : Rat → Rat → Rat) (a b : PyAny) : Option PyAny :=
  match asNum a, asNum b with
  | some (.inl x), some (.inl y) => some (.int (fi x y))
  | some x, some y =>
      let toRat : Sum Int Rat → Rat := fun | .inl n => (n : Rat) | .inr q => q
      some (.float (fq (toRat x) (toRat y)))
  | _, _ => .none

def add : PyAny → PyAny → PyAny
  | .str a, .str b => .str (a ++ b)
  | .list a, .list b => .list (a ++ b)
  | .tuple a, .tuple b => .tuple (a ++ b)
  | a, b => (numBinop (· + ·) (· + ·) a b).getD .none

def sub (a b : PyAny) : PyAny := (numBinop (· - ·) (· - ·) a b).getD .none
def mul : PyAny → PyAny → PyAny
  | .str a, .int n => .str (String.join (List.replicate n.toNat a))
  | .int n, .str a => .str (String.join (List.replicate n.toNat a))
  | a, b => (numBinop (· * ·) (· * ·) a b).getD .none

/-- Not `private`: proofs about `cmp`/`div` in other modules have to unfold it. -/
def toRat : Sum Int Rat → Rat := fun | .inl n => (n : Rat) | .inr q => q

/-- Python `/` is always true division → `float`. -/
def div (a b : PyAny) : PyAny :=
  match asNum a, asNum b with
  | some x, some y => let d := toRat y; if d == 0 then .none else .float (toRat x / d)
  | _, _ => .none

/-- Python `//`: `int//int` stays `int` (floored), else a floored `float`. -/
def floordiv (a b : PyAny) : PyAny :=
  match asNum a, asNum b with
  | some (.inl x), some (.inl y) => if y == 0 then .none else .int (pyFloorDiv x y)
  | some x, some y => let d := toRat y; if d == 0 then .none else .float ((Rat.floor (toRat x / d) : Int) : Rat)
  | _, _ => .none

/-- Python `%`: `int%int` stays `int`, else float modulo `a - b*⌊a/b⌋`. -/
def mod (a b : PyAny) : PyAny :=
  match asNum a, asNum b with
  | some (.inl x), some (.inl y) => if y == 0 then .none else .int (pyMod x y)
  | some x, some y =>
      let xr := toRat x; let yr := toRat y
      if yr == 0 then .none else .float (xr - yr * ((Rat.floor (xr / yr) : Int) : Rat))
  | _, _ => .none

/-- Python `**`: `int**(≥0)` stays `int`; an integer exponent otherwise gives a `float`; a fractional
exponent is transcendental (soft-`none`). -/
def pow (a b : PyAny) : PyAny :=
  match asNum a, asNum b with
  | some (.inl x), some (.inl y) => if y ≥ 0 then .int (x ^ y.toNat) else .float ((toRat (.inl x)) ^ y)
  | some x, some (.inl y) => .float ((toRat x) ^ y)
  -- FRACTIONAL exponent (`4 ** 0.5`): a Rat base to a Rat power is generally irrational, so compute it
  -- as a `Float` (like Python) and box the result — `int(4 ** 0.5)` = 2 only if `2.0` comes back
  -- exact, so this must go through `Float.pow` (correctly rounded), not a stuck `.none`.
  | some x, some (.inr q) => .float (floatToRat (Float.pow (Rat.toFloat (toRat x)) (Rat.toFloat q)))
  | _, _ => .none

/-- The integer value of a boxed `int`/`bool`, for the integer-only bitwise/shift operators. -/
def asInt : PyAny → Option Int
  | .int n => some n
  | .bool b => some (if b then 1 else 0)
  | _ => Option.none

def bitOp (f : Int → Int → Int) (a b : PyAny) : PyAny :=
  match asInt a, asInt b with | some x, some y => .int (f x y) | _, _ => .none
def shl (a b : PyAny) : PyAny := match asInt a, asInt b with | some x, some y => .int (pyShiftLeft x y) | _, _ => .none
def shr (a b : PyAny) : PyAny := match asInt a, asInt b with | some x, some y => .int (pyShiftRight x y) | _, _ => .none

/-- Numeric/string comparison, `none` when the operands are incomparable (as Python raises). -/
def cmp (a b : PyAny) : Option Ordering :=
  match a, b with
  | .str x, .str y => some (compare x y)
  | .list x, .list y => some (compare (x.map (·.toStr false)) (y.map (·.toStr false)))
  | .tuple x, .tuple y => some (compare (x.map (·.toStr false)) (y.map (·.toStr false)))
  -- No `set` arm on purpose: Python orders sets by subset, which is partial, so `none` is honest.
  | _, _ => match asNum a, asNum b with
      | some x, some y => some (compare (toRat x) (toRat y))
      | _, _ => Option.none

def blt (a b : PyAny) : Bool := a.cmp b == some .lt
def ble (a b : PyAny) : Bool := a.cmp b == some .lt || a.cmp b == some .eq

/-- Python `==`: numeric across the tower (`5 == 5.0`), else structural (`5 == "5"` is `False`). -/
partial def beq (a b : PyAny) : Bool :=
  match asNum a, asNum b with
  | some x, some y => toRat x == toRat y
  | _, _ => match a, b with
      | .str x, .str y => x == y
      | .none, .none => true
      | .list x, .list y => x.length == y.length && (x.zip y).all fun (p, q) => beq p q
      | .tuple x, .tuple y => x.length == y.length && (x.zip y).all fun (p, q) => beq p q
      -- Set equality ignores insertion order.
      | .set x, .set y => x.length == y.length && x.all fun v => y.any (beq v)
      | .obj c x, .obj d y => c == d && x.length == y.length &&
          (x.zip y).all fun ((k, v), (k', v')) => k == k' && beq v v'
      -- Dict equality ignores insertion order.
      | .dict x, .dict y => x.length == y.length && x.all fun (k, v) =>
          (y.find? (fun (k', _) => beq k k')).any fun (_, v') => beq v v'
      | _, _ => false

end PyAny

instance : PyHAdd PyAny PyAny PyAny where hAdd := PyAny.add
instance : PyHSub PyAny PyAny PyAny where hSub := PyAny.sub
instance : PyHMul PyAny PyAny PyAny where hMul := PyAny.mul

/-- Mixed `PyAny op scalar` / `scalar op PyAny`: box the scalar and dispatch on the tags, so
arithmetic on an un-inferred (boxed) value against an `Int`/`ℚ` literal works (`x * 2` where `x` is a
`PyAny` element of an untyped param). Low priority so the exact `PyAny × PyAny` instances win. -/
instance (priority := low) {α} [PyToValue α] : PyHAdd PyAny α PyAny where hAdd a b := PyAny.add a (PyToValue.toValue b)
instance (priority := low) {α} [PyToValue α] : PyHAdd α PyAny PyAny where hAdd a b := PyAny.add (PyToValue.toValue a) b
instance (priority := low) {α} [PyToValue α] : PyHSub PyAny α PyAny where hSub a b := PyAny.sub a (PyToValue.toValue b)
instance (priority := low) {α} [PyToValue α] : PyHSub α PyAny PyAny where hSub a b := PyAny.sub (PyToValue.toValue a) b
instance (priority := low) {α} [PyToValue α] : PyHMul PyAny α PyAny where hMul a b := PyAny.mul a (PyToValue.toValue b)
instance (priority := low) {α} [PyToValue α] : PyHMul α PyAny PyAny where hMul a b := PyAny.mul (PyToValue.toValue a) b

instance : PyHDiv PyAny PyAny PyAny where hDiv := PyAny.div
instance : PyModulo PyAny PyAny PyAny where hMod := PyAny.mod
instance : PyHPow PyAny PyAny PyAny where hPow := PyAny.pow
instance (priority := low) {α} [PyToValue α] : PyHDiv PyAny α PyAny where hDiv a b := PyAny.div a (PyToValue.toValue b)
instance (priority := low) {α} [PyToValue α] : PyHDiv α PyAny PyAny where hDiv a b := PyAny.div (PyToValue.toValue a) b
instance (priority := low) {α} [PyToValue α] : PyModulo PyAny α PyAny where hMod a b := PyAny.mod a (PyToValue.toValue b)
instance (priority := low) {α} [PyToValue α] : PyModulo α PyAny PyAny where hMod a b := PyAny.mod (PyToValue.toValue a) b
instance (priority := low) {α} [PyToValue α] : PyHPow PyAny α PyAny where hPow a b := PyAny.pow a (PyToValue.toValue b)
instance (priority := low) {α} [PyToValue α] : PyHPow α PyAny PyAny where hPow a b := PyAny.pow (PyToValue.toValue a) b

/-- `==` on `PyAny` is numeric across the tower (`5 == 5.0`), replacing the structural derived `BEq`. -/
instance : BEq PyAny := ⟨PyAny.beq⟩

instance : LT PyAny := ⟨fun a b => PyAny.blt a b = true⟩
instance : Generic.PyOrd PyAny := ⟨PyAny.blt⟩
instance : Generic.PyLe PyAny := ⟨PyAny.ble⟩
instance : LE PyAny := ⟨fun a b => PyAny.ble a b = true⟩
instance (a b : PyAny) : Decidable (a < b) := inferInstanceAs (Decidable (PyAny.blt a b = true))
instance (a b : PyAny) : Decidable (a ≤ b) := inferInstanceAs (Decidable (PyAny.ble a b = true))

instance : PyFloorDiv PyAny PyAny PyAny where floorDiv := PyAny.floordiv
instance : PyBitAnd PyAny PyAny PyAny where bitAnd := PyAny.bitOp (fun x y => pyBitAnd x y)
instance : PyBitOr PyAny PyAny PyAny where bitOr := PyAny.bitOp (fun x y => pyBitOr x y)
instance : PyBitXor PyAny PyAny PyAny where bitXor := PyAny.bitOp (fun x y => pyBitXor x y)
instance : PyShiftLeft PyAny PyAny PyAny where shiftLeft := PyAny.shl
instance : PyShiftRight PyAny PyAny PyAny where shiftRight := PyAny.shr
instance (priority := low) {α} [PyToValue α] : PyFloorDiv PyAny α PyAny where floorDiv a b := PyAny.floordiv a (PyToValue.toValue b)
instance (priority := low) {α} [PyToValue α] : PyFloorDiv α PyAny PyAny where floorDiv a b := PyAny.floordiv (PyToValue.toValue a) b
instance (priority := low) {α} [PyToValue α] : PyBitAnd PyAny α PyAny where bitAnd a b := PyAny.bitOp (fun x y => pyBitAnd x y) a (PyToValue.toValue b)
instance (priority := low) {α} [PyToValue α] : PyBitAnd α PyAny PyAny where bitAnd a b := PyAny.bitOp (fun x y => pyBitAnd x y) (PyToValue.toValue a) b
instance (priority := low) {α} [PyToValue α] : PyBitOr PyAny α PyAny where bitOr a b := PyAny.bitOp (fun x y => pyBitOr x y) a (PyToValue.toValue b)
instance (priority := low) {α} [PyToValue α] : PyBitOr α PyAny PyAny where bitOr a b := PyAny.bitOp (fun x y => pyBitOr x y) (PyToValue.toValue a) b
instance (priority := low) {α} [PyToValue α] : PyBitXor PyAny α PyAny where bitXor a b := PyAny.bitOp (fun x y => pyBitXor x y) a (PyToValue.toValue b)
instance (priority := low) {α} [PyToValue α] : PyBitXor α PyAny PyAny where bitXor a b := PyAny.bitOp (fun x y => pyBitXor x y) (PyToValue.toValue a) b
instance (priority := low) {α} [PyToValue α] : PyShiftLeft PyAny α PyAny where shiftLeft a b := PyAny.shl a (PyToValue.toValue b)
instance (priority := low) {α} [PyToValue α] : PyShiftLeft α PyAny PyAny where shiftLeft a b := PyAny.shl (PyToValue.toValue a) b
instance (priority := low) {α} [PyToValue α] : PyShiftRight PyAny α PyAny where shiftRight a b := PyAny.shr a (PyToValue.toValue b)
instance (priority := low) {α} [PyToValue α] : PyShiftRight α PyAny PyAny where shiftRight a b := PyAny.shr (PyToValue.toValue a) b

/-- `float(x)` / the `/`-in-run-twin cast on a boxed value: read its numeric tag as a `Float`. -/
instance : PyFloatCast PyAny where
  pyFloat v := match PyAny.asNum v with
    | some (.inl n) => Float.ofInt n
    | some (.inr q) => q.toFloat
    | Option.none => 0.0

/-- A boxed divisor of `0`, `False` or `0.0` is what the raising division forms test for. -/
instance : PyIsZero PyAny where
  isZero v := match PyAny.asNum v with
    | some (.inl n) => n == 0
    | some (.inr q) => q == 0
    | Option.none => false

/-- A boxed `float` makes the raising division forms name the float operation in their message. -/
instance : PyFloatLike PyAny := ⟨fun v => match v with | .float _ => true | _ => false⟩

/-! ### Container protocols — delegate to the boxed value's own instance

A boxed slot that is indexed, iterated, or `len`-ed dispatches on the runtime tag and reuses the
concrete `List`/`String` instance (no reimplementation); the element is reboxed as `PyAny`. This
is why an un-inferred parameter can still be subscripted (`x[i]`, `x[i]=v`), looped, or measured. -/

/-- `d[k]` on a boxed dict: the value under an equal key, `KeyError` when there is none. -/
def PyAny.dictGet (kvs : List (PyAny × PyAny)) (k : PyAny) : PyAny :=
  match kvs.find? (fun (k', _) => PyAny.beq k k') with
  | some (_, v) => v
  | Option.none => PastaLean.pyPanic s!"KeyError: {PyAny.toStr true k}"

/-- `d[k] = v` on a boxed dict: replace the value under an equal key, else append the pair. -/
def PyAny.dictSet (kvs : List (PyAny × PyAny)) (k v : PyAny) : List (PyAny × PyAny) :=
  if kvs.any (fun (k', _) => PyAny.beq k k') then kvs.map fun (k', v') => if PyAny.beq k k' then (k', v) else (k', v')
  else kvs ++ [(k, v)]

/-- The key/value pairs of a boxed dict, in insertion order; any other value has none. -/
def PyAny.pairsOf : PyAny → List (PyAny × PyAny)
  | .dict kvs => kvs
  | _ => []

/-- A boxed dict built from pairs in source order, as a Python display or `{**a, k: v}` builds it: a
repeated key keeps the position of its first occurrence and takes the value of its last. -/
def PyAny.dictOfPairs (kvs : List (PyAny × PyAny)) : PyAny :=
  .dict (kvs.foldl (fun acc (k, v) => PyAny.dictSet acc k v) [])

/-! ### Unboxing: `pyUnbox` reads a boxed value back as a concrete type, by its runtime tag -/

/-- The Python type name of a boxed value, as `TypeError` messages spell it. A class instance is
named by its class, as `type(x).__name__` is. -/
def PyAny.typeName : PyAny → String
  | .int _ => "int"
  | .bool _ => "bool"
  | .str _ => "str"
  | .float _ => "float"
  | .list _ => "list"
  | .dict _ => "dict"
  | .tuple _ => "tuple"
  | .set _ => "set"
  | .obj cls _ => cls
  | .none => "NoneType"

/-- Read a boxed value back as `α`, by its runtime tag. -/
class PyUnbox (α : Type) where
  unbox : PyAny → α

def pyUnbox {α : Type} [PyUnbox α] (v : PyAny) : α := PyUnbox.unbox v

private def unboxMismatch {α : Type} [Inhabited α] (want : String) (v : PyAny) : α :=
  PastaLean.pyPanic s!"TypeError: expected {want}, got {v.typeName}"

instance : PyUnbox PyAny := ⟨id⟩
/-- An `int`; a boxed `bool` reads as `0`/`1`, as Python's arithmetic sees it. -/
instance : PyUnbox Int where
  unbox | .int n => n | .bool b => if b then 1 else 0 | v => unboxMismatch "int" v
instance : PyUnbox Bool where
  unbox | .bool b => b | v => unboxMismatch "bool" v
instance : PyUnbox String where
  unbox | .str s => s | v => unboxMismatch "str" v
/-- A `float` is not widened from an `int`, so `1` never reads back as `1.0`. -/
instance : PyUnbox Rat where
  unbox | .float q => q | v => unboxMismatch "float" v
instance : PyUnbox Float where
  unbox | .float q => Rat.toFloat q | v => unboxMismatch "float" v
instance {α : Type} [PyUnbox α] : PyUnbox (List α) where
  unbox | .list xs => xs.map (fun x => pyUnbox x) | v => unboxMismatch "list" v
instance {α : Type} [PyUnbox α] : PyUnbox (Option α) where
  unbox | .none => none | v => some (pyUnbox v)
instance {κ ν : Type} [BEq κ] [Hashable κ] [PyUnbox κ] [PyUnbox ν] : PyUnbox (Std.HashMap κ ν) where
  unbox
    | .dict kvs => Std.HashMap.ofList (kvs.map fun (k, v) => (pyUnbox k, pyUnbox v))
    | v => unboxMismatch "dict" v

/-- A *typed* list indexed by a *boxed* index (`xs[k]` where `k` is dynamic, e.g. a loop variable
that stayed `PyAny`) — unbox an integer index and delegate to the list instance. -/
instance {α : Type} [Inhabited α] : PyGetItem (List α) PyAny α where
  getItem xs i := match i with | .int n => pyListGetItem xs n | _ => default

/-- A boxed value indexed by a boxed index (list/str position, or dict key). The index is an `outParam`,
so this is the only `PyGetItem PyAny _ _`: codegen boxes a concrete index (TypeInfer's `_any_container`). -/
instance : PyGetItem PyAny PyAny PyAny where
  getItem v i :=
    match i with
    | .int n => match v with
        | .list xs => pyListGetItem xs n
        | .tuple xs => pyListGetItem xs n
        | .str s => .str (pyStringGetItemStr s n)
        | .dict kvs => PyAny.dictGet kvs i
        | _ => .none
    | k => match v with
        | .dict kvs => PyAny.dictGet kvs k
        | _ => .none

/-- `s[k]` on a concrete `String` indexed by a *boxed* index (`k` is a dynamic value that stayed
`PyAny`, e.g. an un-inferred loop variable) — unbox an integer index and delegate to the string
instance; any other index yields the empty string. -/
instance : PyGetItem String PyAny String where
  getItem s i := match i with | .int n => pyStringGetItemStr s n | _ => ""

/-! #### Raising forms

`PyGetItemE` twins of the instances above, for reads the program can observe: what CPython rejects
raises instead of defaulting. -/

/-- `d[k]` on a boxed dict as an `Option`: `none` when no key is equal. -/
def PyAny.dictGet? (kvs : List (PyAny × PyAny)) (k : PyAny) : Option PyAny :=
  (kvs.find? (fun (k', _) => PyAny.beq k k')).map (·.2)

/-- `v[i]` on boxed values as CPython evaluates it: `IndexError` past the end of a list or string,
`KeyError` (message: the key's `repr`) for a missing dict key, `TypeError` for a bad index type or a
value that is not subscriptable. -/
def PyAny.getItemE (v i : PyAny) : Except PyException PyAny :=
  match v, i with
  | .list xs, .int n =>
      match pyListGetItem? xs n with
      | some x => .ok x
      | Option.none => .error (PyException.Raise "IndexError" "list index out of range")
  | .str s, .int n =>
      match pyStringGetItem s n with
      | some c => .ok (.str c.toString)
      | Option.none => .error (PyException.Raise "IndexError" "string index out of range")
  -- A `bool` index is the int `0` or `1` (`["a", "b"][True]` is `"b"`).
  | .list xs, .bool b =>
      match pyListGetItem? xs (if b then 1 else 0) with
      | some x => .ok x
      | Option.none => .error (PyException.Raise "IndexError" "list index out of range")
  | .str s, .bool b =>
      match pyStringGetItem s (if b then 1 else 0) with
      | some c => .ok (.str c.toString)
      | Option.none => .error (PyException.Raise "IndexError" "string index out of range")
  -- A boxed tuple indexes as the total `getItem` reads it, as a list, with the tuple's own messages.
  | .tuple xs, .int n =>
      match pyListGetItem? xs n with
      | some x => .ok x
      | Option.none => .error (PyException.Raise "IndexError" "tuple index out of range")
  | .tuple xs, .bool b =>
      match pyListGetItem? xs (if b then 1 else 0) with
      | some x => .ok x
      | Option.none => .error (PyException.Raise "IndexError" "tuple index out of range")
  | .dict kvs, k =>
      match PyAny.dictGet? kvs k with
      | some x => .ok x
      | Option.none => .error (PyException.Raise "KeyError" (PyAny.toStr true k))
  | .list _, k =>
      .error (PyException.Raise "TypeError" s!"list indices must be integers or slices, not {k.typeName}")
  | .str _, k =>
      .error (PyException.Raise "TypeError" s!"string indices must be integers, not '{k.typeName}'")
  | .tuple _, k =>
      .error (PyException.Raise "TypeError" s!"tuple indices must be integers or slices, not {k.typeName}")
  | v, _ => .error (PyException.Raise "TypeError" s!"'{v.typeName}' object is not subscriptable")

instance : PyGetItemE PyAny PyAny PyAny where
  getItemE := PyAny.getItemE

instance {α : Type} : PyGetItemE (List α) PyAny α where
  getItemE xs i :=
    match i with
    | .int n =>
        match pyListGetItem? xs n with
        | some x => .ok x
        | Option.none => .error (PyException.Raise "IndexError" "list index out of range")
    | .bool b =>
        match pyListGetItem? xs (if b then 1 else 0) with
        | some x => .ok x
        | Option.none => .error (PyException.Raise "IndexError" "list index out of range")
    | k => .error (PyException.Raise "TypeError" s!"list indices must be integers or slices, not {k.typeName}")

instance : PyGetItemE String PyAny String where
  getItemE s i :=
    match i with
    | .int n =>
        match pyStringGetItem s n with
        | some c => .ok c.toString
        | Option.none => .error (PyException.Raise "IndexError" "string index out of range")
    | .bool b =>
        match pyStringGetItem s (if b then 1 else 0) with
        | some c => .ok c.toString
        | Option.none => .error (PyException.Raise "IndexError" "string index out of range")
    | k => .error (PyException.Raise "TypeError" s!"string indices must be integers, not '{k.typeName}'")

instance : PySetItem PyAny PyAny PyAny where
  setItem v k x :=
    match v, k with
    | .list xs, .int i => .list (pySetItem xs i x)
    | .dict kvs, _ => .dict (PyAny.dictSet kvs k x)
    | _, _ => v

instance : PyLen PyAny where
  pyLen
    | .list xs => xs.length
    | .tuple xs => xs.length
    | .set xs => xs.length
    | .str s => s.length
    | .dict kvs => kvs.length
    | _ => 0

instance : PyIterable PyAny PyAny where
  toPyList
    | .list xs => xs
    | .tuple xs => xs
    | .set xs => xs
    | .str s => s.toList.map (fun c => .str c.toString)
    | .dict kvs => kvs.map (·.1)
    | _ => []

instance : PyPrintable PyAny where
  pyStringify := PyAny.toStr false
  pyReprify := PyAny.toStr true
/-- `"".join(xs)` where `xs`'s elements are boxed (an un-inferred `str`/`list[str]` param filtered to
`List PyAny`): a boxed `str` joins as itself, anything else stringifies (Python would `TypeError`, but
the faithful case only ever holds boxed `str`s). -/
instance : PyStringJoin PyAny where
  toJoinString | .str s => s | v => PyAny.toStr false v
/-- A `PyAny` is `None` exactly when it carries the `none` tag. -/
instance : PyIsNone PyAny where isNoneVal | .none => true | _ => false
/-- `d.get(k)` on a `PyAny`-valued dict: a stored `None` and a missing key both read as `PyAny.none`. -/
instance : PyDictGetResult PyAny PyAny := ⟨fun o => o.getD .none⟩
instance : PyTruthy PyAny where
  truthy
    | .int n => n != 0
    | .bool b => b
    | .str s => !s.isEmpty
    | .float q => q != 0
    | .none => false
    | .list xs => !xs.isEmpty
    | .dict kvs => !kvs.isEmpty
    | .tuple xs => !xs.isEmpty
    | .set xs => !xs.isEmpty
    | .obj _ _ => true

/-- Total ordering for `sorted`/`min`/`max`/`Ord`-keyed containers over boxed values. Reuses the
numeric/string/list comparison in `PyAny.cmp`; incomparable tags compare equal (a stable no-op). -/
instance : Ord PyAny := ⟨fun a b => (a.cmp b).getD .eq⟩

/-- Python `abs` on a boxed number; non-numbers pass through. -/
instance : PyAbs PyAny where
  pyAbs
    | .int n => .int (if n < 0 then -n else n)
    | .float q => .float (if q < 0 then -q else q)
    | v => v

/-- Hash a boxed value by tag + payload, so a `PyAny` can key a dict / enter a set. -/
partial def PyAny.pyHash : PyAny → UInt64
  | .int n => mixHash 3 (hash n)
  | .bool b => mixHash 5 (hash b)
  | .str s => mixHash 7 (hash s)
  | .float q => mixHash 11 (mixHash (hash q.num) (hash q.den))
  | .none => 13
  | .list xs => xs.foldl (fun h x => mixHash h x.pyHash) 17
  | .dict kvs => kvs.foldl (fun h (k, v) => mixHash h (mixHash k.pyHash v.pyHash)) 19
  | .tuple xs => xs.foldl (fun h x => mixHash h x.pyHash) 23
  | .set xs => xs.foldl (fun h x => mixHash h x.pyHash) 29
  | .obj c fs => fs.foldl (fun h (k, v) => mixHash h (mixHash (hash k) v.pyHash)) (mixHash 31 (hash c))
instance : Hashable PyAny := ⟨PyAny.pyHash⟩

/-- `float('inf')`/`float('nan')` in a boxed slot becomes a boxed float. -/
instance : PyNonFinite PyAny where nonFinite s := .float (PyNonFinite.nonFinite s)

/-! ### More container/value protocols on a boxed value — same delegate-by-tag design as above.
These let an un-inferred (`PyAny`) parameter be `int()`-cast, membership-tested, `count`-ed, sliced,
sorted, and summed, reusing the concrete `List`/`String` runtime and reboxing results. -/

/-- The `TypeError` text of `int(x)` for a boxed value that is neither a number nor a string. -/
def PyAny.intCastTypeError (v : PyAny) : String :=
  s!"int() argument must be a string, a bytes-like object or a real number, not '{v.typeName}'"

/-- `int(x)` on a boxed value: numeric tags read directly (float truncates toward zero, matching
Python `int()`); a string reads as `int()` of a `str` does; `None`, a list or a dict is a `pyPanic`
(`TypeError`, logically `0`). -/
instance : PyIntCast PyAny where
  pyInt
    | .int n => n
    | .bool b => if b then 1 else 0
    | .float q => q.num.tdiv (q.den : Int)
    | .str s => PyIntCast.pyInt s
    | v => PastaLean.pyPanic s!"TypeError: {v.intCastTypeError}"

/-- The raising `int(x)` on a boxed value: what the total form reads, with `ValueError` for text that
is not an integer literal and `TypeError` for `None`, a list or a dict. -/
def PyAny.intCastE : PyAny → Except PyException Int
  | .int n => .ok n
  | .bool b => .ok (if b then 1 else 0)
  | .float q => .ok (q.num.tdiv (q.den : Int))
  | .str s => PyIntCastE.pyIntE s
  | v => .error (PyException.Raise "TypeError" v.intCastTypeError)

instance : PyIntCastE PyAny where
  pyIntE := PyAny.intCastE

/-- `needle in x` on a boxed container: list membership (element equality) or substring test.
`β` is an `outParam`, so a concrete needle (e.g. `ℤ`) coerces to `PyAny` via `CoeTail`; only this
single `PyAny PyAny` instance may exist for the boxed container (extra ones break resolution). -/
instance : PyContains PyAny PyAny where
  contains
    | .list xs, v => xs.contains v
    | .tuple xs, v => xs.contains v
    | .set xs, v => xs.any (PyAny.beq v)
    | .str s, .str t => pyStrContainsSubstr s t
    | .dict kvs, k => kvs.any fun (k', _) => PyAny.beq k k'
    | _, _ => false

/-- `x.count(v)` on a boxed list (occurrence count) or string (substring count). -/
instance : PyCount PyAny PyAny where
  pyCount
    | .list xs, v => pyListCount xs v
    | .tuple xs, v => pyListCount xs v
    | .str s, .str t => pyStringCount s t
    | _, _ => 0

/-- `x.index(v)` / `x.find(v)` on a boxed list (element position) or string (substring position).
`index` raises when absent, `find` returns `-1`; both honour Python's optional `start`. -/
instance : PyIndex PyAny PyAny where
  pyIndex v needle start :=
    match v, needle with
    | .list xs, _ => PyIndex.pyIndex xs needle start
    | .tuple xs, _ => PyIndex.pyIndex xs needle start
    | .str s, .str t => pyStringIndex s t start
    | _, _ => pyPanic "ValueError: value not found"
instance : PyFind PyAny PyAny where
  pyFind v needle start :=
    match v, needle with
    | .list xs, _ => PyFind.pyFind xs needle start
    | .tuple xs, _ => PyFind.pyFind xs needle start
    | .str s, .str t => pyStringFind s t start
    | _, _ => -1

/-- `x.remove(v)` on a boxed list or set; other tags pass through. A missing element raises in
both cases, so each delegates to the concrete runtime rather than returning the receiver. -/
instance : PyRemove PyAny PyAny where
  pyRemove
    | .list xs, v => .list (pyListRemove xs v)
    | .set xs, v =>
        if xs.any (PyAny.beq v) then .set (xs.filter (fun y => !PyAny.beq v y))
        else pyPanic "KeyError: set.remove(x): x not in set"
    | v, _ => v

/-- `x.clear()` empties a boxed list or dict; other tags pass through. -/
instance : PyClear PyAny where
  pyClear
    | .list _ => .list []
    | .dict _ => .dict []
    | .set _ => .set []
    | v => v

/-- `x.update(y)` on a boxed dict: `y`'s pairs overwrite `x`'s. -/
instance : PyUpdate PyAny PyAny where
  pyUpdate
    | .dict kvs, .dict other => .dict (other.foldl (fun acc (k, v) => PyAny.dictSet acc k v) kvs)
    | .set xs, other =>
        .set ((pyIter other).foldl (fun acc v => if acc.any (PyAny.beq v) then acc else acc ++ [v]) xs)
    | v, _ => v

/-! A boxed receiver with a CONCRETE needle (`xs.count(2)` where only `xs` was boxed). The needle
type is an input to these classes, and codegen ascribes it, so no coercion fires: one generic
instance per class boxes it instead, replacing the per-needle-type copies this file used to carry. -/
instance (priority := low) {β} [PyToValue β] : PyCount PyAny β where
  pyCount v x := pyCount v (toValue x)
instance (priority := low) {β} [PyToValue β] : PyFind PyAny β where
  pyFind v x start := pyFind v (toValue x) start
instance (priority := low) {β} [PyToValue β] : PyIndex PyAny β where
  pyIndex v x start := pyIndex v (toValue x) start
instance (priority := low) {β} [PyToValue β] : PyRemove PyAny β where
  pyRemove v x := pyRemove v (toValue x)

/-- `sum(x)` over a boxed iterable: each element is already a `PyAny`, folded with boxed `+`. -/
instance : PySummand PyAny PyAny := ⟨id⟩

/-- `x[lo:hi:step]` on a boxed list/string; other tags pass through unchanged. -/
instance : PySlice PyAny where
  slice v lo hi step := match v with
    | .list xs => .list (pyListSliceStep xs lo hi step)
    | .tuple xs => .tuple (pyListSliceStep xs lo hi step)
    | .str s => .str (pyStringSliceStep s lo hi step)
    | _ => v

/-- `sorted(x)` on a boxed list (or string → sorted chars); reuses `Ord PyAny`. -/
instance : PySort PyAny PyAny where
  pySort
    | .list xs => PySort.pySort xs
    | .tuple xs => PySort.pySort xs
    | .set xs => PySort.pySort xs
    | .str s => PySort.pySort (s.toList.map (fun c => PyAny.str c.toString))
    | .dict kvs => PySort.pySort (kvs.map (·.1))
    | _ => []

/-- Decode a JSON value into `PyAny`, PRESERVING Python's int-vs-float distinction (a JSON number with
no fractional part is `.int`, otherwise `.float`). Used by the test harness to feed a `PyAny`-typed
parameter (e.g. `any_int`, which does `type(x) == int`) without collapsing every number to `Float`. -/
partial def PyAny.ofJson? : Lean.Json → Except String PyAny
  | .null   => .ok .none
  | .bool b => .ok (.bool b)
  | .str s  => .ok (.str s)
  | .num n  => .ok (if n.exponent == 0 then .int n.mantissa
                    else .float ((n.mantissa : Rat) / ((10 ^ n.exponent : Nat) : Rat)))
  | .arr xs => do let l ← xs.toList.mapM PyAny.ofJson?; .ok (.list l)
  | .obj kvs => do
      let l ← kvs.toList.mapM fun (k, v) => do return (PyAny.str k, ← PyAny.ofJson? v)
      .ok (.dict l)

instance : Lean.FromJson PyAny := ⟨PyAny.ofJson?⟩

end PastaLean
