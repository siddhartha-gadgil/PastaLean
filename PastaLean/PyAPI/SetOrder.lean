import PastaLean.Imports

namespace PastaLean

/-!
CPython's iteration order for a `set`.

A CPython set is an open-addressing hash table that iterates its slots in ascending index order, so
the order depends on each element's hash, on the table size, and on how earlier elements collided. For
small ints it is neither insertion order nor sorted order: `list({3, 1, 2})` is `[1, 2, 3]`, but
`list({10, 2, 7})` is `[10, 2, 7]`.

`cpySetTableOrder` replays a list of distinct elements into a model of that table and reads the slots
back. The model follows `Objects/setobject.c` in CPython 3.13:
* the table starts with 8 slots, and an int hashes as `pyIntHash`;
* an insert tries slot `hash & mask`; when the nine slots after it still fit in the table it tries those
  too; then it perturbs (`perturb >>= 5`, `i = 5 * i + 1 + perturb`, modulo the table size) and repeats;
* after an insert that takes an empty slot, a table with `used * 5 >= mask * 3` is rebuilt with the
  smallest power-of-two size above `4 * used` (`2 * used` past 50000 entries), re-inserting its entries
  in slot order.

The model does not cover:
* deletions: CPython leaves dummy entries that shift later probes and count toward growth;
* how CPython sizes the table up front when it builds a set from another set or from a dict (the copy
  that starts `a | b` is one), and the in-place steps of `a ^ b`;
* the copy-and-discard branch of `a - b`, which CPython takes when `len(a) >> 2 > len(b)`: it copies
  `a`'s table and removes the elements of `b` in place, where the model rebuilds the result from the
  elements of `a` that survive;
* `a -= b`, which CPython runs in place on the table of `a` whatever the sizes of the operands;
* a constant set display of more than two elements, which CPython builds by merging a frozenset constant
  into a table that is presized only for more than four constants;
* element types without a deterministic hash. CPython hashes `str` and `bytes` with a per-process random
  seed, so no fixed order exists to model. Those element types keep insertion order.
-/

/-- CPython's `hash(n)` for an `int`: the magnitude reduced modulo the Mersenne prime `2^61 - 1` with
the sign kept, and `-1` mapped to `-2` (CPython reserves `-1` as an error marker). -/
def pyIntHash (n : Int) : Int :=
  let h : Int := ((n.natAbs % 2305843009213693951 : Nat) : Int)
  let s : Int := if n < 0 then -h else h
  if s == -1 then -2 else s

/-- A hash as the unsigned 64-bit word CPython's table code works with (`(size_t)hash`). -/
def pyHashWord (h : Int) : UInt64 :=
  (Int.emod h 18446744073709551616).toNat.toUInt64

/-- The slot a new element lands in, in CPython's probe order. It tries slot `i`, then, when the nine
slots after it still fit in the table, those nine, then perturbs (`perturb >>= 5`,
`i = 5 * i + 1 + perturb`, modulo the table size) and repeats. The `Nat` in front is fuel that keeps the
function total: once `perturb` reaches 0 the recurrence visits every slot, so an empty slot is found long
before the fuel runs out. -/
def cpyProbe {α : Type} (t : Array (Option (UInt64 × α))) (mask : Nat) :
    Nat → Nat → UInt64 → Nat
  | 0, _, _ => (t.findIdx? (fun s => s.isNone)).getD 0
  | fuel + 1, i, perturb =>
      let span := if i + 9 ≤ mask then 9 else 0
      match (List.range (span + 1)).find? (fun j => (t.getD (i + j) none).isNone) with
      | some j => i + j
      | none =>
          let perturb' := perturb >>> 5
          cpyProbe t mask fuel ((i * 5 + 1 + perturb'.toNat) % (mask + 1)) perturb'

/-- Put an element with hash word `hw` into its slot. -/
def cpyPlace {α : Type} (t : Array (Option (UInt64 × α))) (hw : UInt64) (x : α) :
    Array (Option (UInt64 × α)) :=
  let i := cpyProbe t (t.size - 1) (t.size * 2 + 64) (hw.toNat % t.size) hw
  t.set! i (some (hw, x))

/-- The size CPython grows a table to: the smallest power of two above `minused`, and never below 8. -/
def cpyNewSize (minused : Nat) : Nat :=
  (List.range 64).foldl (fun size _ => if size ≤ minused then size * 2 else size) 8

/-- Rebuild a table with `size` slots, re-inserting every live entry in slot order. -/
def cpyResize {α : Type} (t : Array (Option (UInt64 × α))) (size : Nat) :
    Array (Option (UInt64 × α)) :=
  t.foldl (fun acc slot =>
    match slot with
    | some (hw, x) => cpyPlace acc hw x
    | none => acc) (Array.replicate size none)

/-- Insert a new element into a table holding `used` entries, and grow the table when it is two-thirds
full (`used * 5 >= mask * 3`), as CPython does after an insert that takes an empty slot. -/
def cpyInsert {α : Type} (t : Array (Option (UInt64 × α))) (used : Nat) (hw : UInt64) (x : α) :
    Array (Option (UInt64 × α)) × Nat :=
  let t' := cpyPlace t hw x
  let used' := used + 1
  if used' * 5 < (t'.size - 1) * 3 then (t', used')
  else (cpyResize t' (cpyNewSize (if used' > 50000 then used' * 2 else used' * 4)), used')

/-- The order CPython iterates the elements of a set in, given the distinct elements in the order they
were inserted and each element's hash. -/
def cpySetTableOrder {α : Type} (hash : α → Int) (xs : List α) : List α :=
  let init : Array (Option (UInt64 × α)) × Nat := (Array.replicate 8 none, 0)
  let final := xs.foldl (fun (t, used) x => cpyInsert t used (pyHashWord (hash x)) x) init
  final.1.toList.filterMap (fun s => s.map Prod.snd)

/-- The order a set of `α` iterates in, as a function of its elements in insertion order. Element types
CPython hashes deterministically (`Int`, `Bool`) replay CPython's table; every other type keeps
insertion order, which is the best a model can do when CPython's own order is not fixed.

The instance is chosen where the element type is known. A helper that is polymorphic in `α` gets the
insertion-order default even when its callers use `Int`; generated code is monomorphic where sets are
observed. -/
class PySetObservedOrder (α : Type) where
  observe : List α → List α

instance (priority := low) {α : Type} : PySetObservedOrder α := ⟨id⟩

instance : PySetObservedOrder Int := ⟨cpySetTableOrder pyIntHash⟩

/-- `False` hashes as `0` and `True` as `1`. -/
instance : PySetObservedOrder Bool := ⟨cpySetTableOrder (fun (b : Bool) => if b then (1 : Int) else 0)⟩

end PastaLean
