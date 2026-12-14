import PastaLean.Imports
import PastaLean.PyAPI.Dicts
import PastaLean.PyAPI.PyPrint
import PastaLean.PyAPI.PyAny
import PastaLean.PyAPI.Types
import PastaLean.PyAPI.CommonProtocols.Bool
import PastaLean.PyAPI.CommonProtocols.Clear
import PastaLean.PyAPI.CommonProtocols.GetItem
import PastaLean.PyAPI.CommonProtocols.Iterable
import PastaLean.PyAPI.CommonProtocols.Length
import PastaLean.PyAPI.CommonProtocols.Mapping
import PastaLean.PyAPI.CommonProtocols.Membership
import PastaLean.PyAPI.CommonProtocols.Pop
import PastaLean.PyAPI.CommonProtocols.SetItem
import PastaLean.PyAPI.CommonProtocols.Sorting
import PastaLean.PyAPI.CommonProtocols.Truthy
import PastaLean.PyAPI.CommonProtocols.Update

namespace PastaLean

/-!
Python-style dictionaries that keep insertion order.

CPython iterates, prints, and serializes a dict in the order its keys were first inserted: updating a
key keeps its position, and deleting a key and inserting it again moves it to the end. A
`Std.HashMap` iterates in bucket order, so a typed dict is a `PyDict`: the keys in insertion order
(`order`) next to a `Std.HashMap` (`map`) that holds the values and answers lookups in O(1).

Every order-observing protocol (iteration, `items`/`keys`/`values`, printing, boxing for
`json.dumps`) reads `order`. Lookup, membership, and length never depend on it. `order` and `map`
hold the same keys because every operation below builds both together; like `PySet`, the structure
carries no proof of that.

Dicts are immutable values here, as for the other runtime containers: `d[k] = v` rebuilds the dict
and codegen reassigns the variable. Keys need `BEq` and `Hashable` (Python dict keys are hashable).
-/

structure PyDict (κ ν : Type) [BEq κ] [Hashable κ] where
  /-- The keys in insertion order. An `Array`, so an insert is O(1) amortized (a `List` end-append is
  O(n), which reintroduces O(n²) over an insert loop). Observations convert it once via `toList`. -/
  order : Array κ
  /-- The values, and the O(1) lookup. Its own iteration order is never observed. -/
  map : Std.HashMap κ ν

variable {κ ν : Type} [BEq κ] [Hashable κ]

def PyDict.empty : PyDict κ ν := ⟨#[], ∅⟩

/-- A hoisted `let mut d := default` resolves to the empty dict, as for `PySet`. -/
instance : Inhabited (PyDict κ ν) := ⟨PyDict.empty⟩
instance : EmptyCollection (PyDict κ ν) := ⟨PyDict.empty⟩

/-- Set `k` to `v`. An existing key keeps its position; a new key goes at the end. -/
def PyDict.insert (d : PyDict κ ν) (k : κ) (v : ν) : PyDict κ ν :=
  if d.map.contains k then ⟨d.order, d.map.insert k v⟩ else ⟨d.order.push k, d.map.insert k v⟩

/-- Remove `k` if present (no error when it is absent, like `Std.HashMap.erase`). -/
def PyDict.erase (d : PyDict κ ν) (k : κ) : PyDict κ ν :=
  ⟨d.order.filter (fun y => y != k), d.map.erase k⟩

/-- The `(key, value)` pairs in insertion order. -/
def PyDict.toPairs (d : PyDict κ ν) : List (κ × ν) :=
  d.order.toList.filterMap (fun k => (d.map.get? k).map (fun v => (k, v)))

/-- Build a dict from key/value pairs, as `{k1: v1, k2: v2}` and a dict comprehension do. Inserting
the pairs one by one gives CPython's law for a repeated key: the first insertion fixes its position
and the last value wins. -/
def PyDict.ofList (kvs : List (κ × ν)) : PyDict κ ν :=
  kvs.foldl (fun d (k, v) => d.insert k v) PyDict.empty

/-- A `PyDict` is a mapping source for `dict(...)` and `update(...)`: its pairs in insertion order.
This outranks the low-priority iterable instance, so a dict whose keys are pairs copies as a mapping
rather than as a list of its keys. -/
instance : PyDictSource (PyDict κ ν) κ ν where
  toPairs d := d.toPairs

/-- Python `dict(source)`: build an insertion-ordered dict from a mapping (a copy, in the mapping's
order) or from an iterable of key/value pairs (e.g. `dict(zip(keys, values))`). The
`Std.HashMap`-typed `pyDict` stays for code generated before dicts became `PyDict`. -/
def pyDictOf {γ : Type} [PyDictSource γ κ ν] (src : γ) : PyDict κ ν :=
  PyDict.ofList (PyDictSource.toPairs src)

/-- `dict.fromkeys(keys, value)`: each key once, in first-seen order, all mapped to `value`. -/
def pyDictFromKeys {γ : Type} [PyIterable γ κ] (keys : γ) (value : ν) : PyDict κ ν :=
  (pyIter keys).foldl (fun d k => d.insert k value) PyDict.empty

/-! ### Protocol instances: order-observing ones read `order`; lookups use only `map`. -/

/-- `d[k]` reads the value; a missing key panics with a `KeyError`, matching Python's strict `d[k]`. -/
instance [Inhabited ν] : PyGetItem (PyDict κ ν) κ ν where
  getItem d k :=
    match d.map.get? k with
    | some v => v
    | none => PastaLean.pyPanic "KeyError"

/-- The raising `d[k]` (`PyGetItemE`), for a read the program can observe: a missing key raises `KeyError`
whose message is the key's `repr`, as the `Std.HashMap` instance does. Without it the low-priority
instance over `PyGetItem` would read a missing key as the panicking default. -/
instance [PyPrintable κ] : PyGetItemE (PyDict κ ν) κ ν where
  getItemE d k :=
    match d.map.get? k with
    | some v => .ok v
    | none => .error (PyException.Raise "KeyError" (pyReprify k))

/-- Lean's own indexing, shaped like the `Std.HashMap` instance. Codegen emits `getElem!` for a key
written as a negated attribute, element or non-integer constant (`d[-o.b]`, `d[-xs[0]]`; see
`PyGens/Core/Subscript.lean`), and it reads the dict as `d[k]` does, with the same `KeyError`. -/
instance : GetElem? (PyDict κ ν) κ ν (fun d k => k ∈ d.map) where
  getElem d k h := d.map.get k h
  getElem? d k := d.map.get? k
  getElem! d k := pyGetItem d k

instance : PySetItem (PyDict κ ν) κ ν where
  setItem d k v := d.insert k v

instance [Inhabited ν] : PyModifyItem (PyDict κ ν) κ ν where
  modifyItem d k g := d.insert k (g (d.map.getD k default))

/-- `del d[k]` drops the key from both the map and the insertion order. -/
instance : PyDelItem (PyDict κ ν) κ where
  delItem d k := d.erase k

instance : PyMapGet (PyDict κ ν) κ ν where
  get? d k := d.map.get? k

/-- `d.update(pairs)` inserts the pairs in order: a new key goes at the end, an existing key keeps its
position. -/
instance : PyDictUpdate (PyDict κ ν) κ ν where
  update d updates := updates.foldl (fun acc (k, v) => acc.insert k v) d

/-- `d.update(src)` for a mapping or an iterable of pairs (another dict, a `Counter`, `zip(...)`):
the pairs are stored in order, so a new key goes at the end and an existing key keeps its position. -/
instance {γ : Type} [PyDictSource γ κ ν] : PyUpdate (PyDict κ ν) γ where
  pyUpdate d src := PyDictUpdate.update d (PyDictSource.toPairs src)

/-- `a | b` and `a |= b` (Python 3.9): `a`'s pairs, then `b`'s; a key in both keeps `a`'s position and
takes `b`'s value. -/
instance : PyBitOr (PyDict κ ν) (PyDict κ ν) (PyDict κ ν) where
  bitOr a b := b.toPairs.foldl (fun acc (k, v) => acc.insert k v) a

instance : PyContains (PyDict κ ν) κ where
  contains d k := d.map.contains k

instance : PyLen (PyDict κ ν) where
  pyLen d := d.order.size

instance : PyTruthy (PyDict κ ν) where
  truthy d := !d.order.isEmpty

instance : PyBool (PyDict κ ν) where
  pyBool d := d.order.size != 0

instance : PyClear (PyDict κ ν) where
  pyClear _ := PyDict.empty

/-- A dict iterates over its keys in insertion order, as Python's default dict iteration does. -/
instance : PyIterable (PyDict κ ν) κ where
  toPyList d := d.order.toList

instance {m : Type → Type} [Monad m] : ForIn m (PyDict κ ν) κ where
  forIn d init f := forIn d.order.toList init f

/-- `items()`, `keys()` and `values()` are all read from `toPairs`, so the three lists always have the
same length and the same order. -/
instance : PyItems (PyDict κ ν) κ ν where
  pyItems d := d.toPairs

instance : PyKeys (PyDict κ ν) κ where
  pyKeys d := d.toPairs.map Prod.fst

instance : PyAnys (PyDict κ ν) ν where
  pyAnys d := d.toPairs.map Prod.snd

/-- `d.pop(key[, default])`: the value at `key` (or `default`) and the dict without it. -/
instance : PyPop (PyDict κ ν) κ ν where
  pyPop d key default :=
    match d.map.get? key with
    | some value => (some value, d.erase key)
    | none => (default, d)

instance [Inhabited ν] : PyDictKeyPop (PyDict κ ν) κ ν where
  keyPopValue d key := (d.map.get? key).getD default
  keyGetOr d key dflt := (d.map.get? key).getD dflt
  keyPopRest d key := d.erase key

instance : PyPopOneRest (PyDict κ ν) κ where popOneRest d k := d.erase k

/-- `d.pop(k)` with `k` absent raises `KeyError`, as `d[k]` does. -/
instance [Inhabited ν] : PyPopOneVal (PyDict κ ν) κ ν where
  popOneValue d k :=
    match d.map.get? k with
    | some v => v
    | none => PastaLean.pyPanic "KeyError"

/-- `d.popitem()` removes the last key in insertion order; an empty dict raises `KeyError`. -/
instance : PyPopItemRest (PyDict κ ν) where
  popItemRest d :=
    match d.order.back? with
    | some k => ⟨d.order.pop, d.map.erase k⟩
    | none => PastaLean.pyPanic "KeyError: 'popitem(): dictionary is empty'"

instance [Inhabited κ] [Inhabited ν] : PyPopItemVal (PyDict κ ν) κ ν where
  popItemValue d :=
    match d.order.back?.bind (fun k => (d.map.get? k).map (fun v => (k, v))) with
    | some pair => pair
    | none => PastaLean.pyPanic "KeyError: 'popitem(): dictionary is empty'"

/-- `sorted(d)` sorts a dict's keys. -/
instance [Ord κ] : PySort (PyDict κ ν) κ where
  pySort d := d.order.toList.mergeSort pyOrdLe

/-- Python equality is by content and ignores insertion order. -/
instance [BEq ν] : BEq (PyDict κ ν) where
  beq a b := a.order.size == b.order.size && a.toPairs.all (fun (k, v) => b.map.get? k == some v)

/-- Dicts print in insertion order, as CPython does. (The `Std.HashMap` instance sorts by printed key,
because a hash map has no order to show.) -/
instance [PyPrintable κ] [PyPrintable ν] : PyPrintable (PyDict κ ν) where
  pyStringify d :=
    "{" ++ String.intercalate ", " (d.toPairs.map fun (k, v) => pyReprify k ++ ": " ++ pyReprify v) ++ "}"

instance [Repr κ] [Repr ν] : Repr (PyDict κ ν) where
  reprPrec d prec := Repr.addAppParen ("PastaLean.PyDict.ofList " ++ reprArg d.toPairs) prec

instance [Lean.ToJson κ] [Lean.ToJson ν] : Lean.ToJson (PyDict κ ν) where
  toJson d := Lean.toJson d.toPairs

instance [Lean.FromJson κ] [Lean.FromJson ν] : Lean.FromJson (PyDict κ ν) where
  fromJson? j := do
    let kvs ← Lean.fromJson? (α := List (κ × ν)) j
    pure (PyDict.ofList kvs)

instance : PyTyped (PyDict κ ν) where
  pyTypeOf _ := .dict .unknown .unknown

/-- A `PyDict` boxes in insertion order. `json.dumps` takes a `PyAny`, so this is the order it writes. -/
instance [PyToValue κ] [PyToValue ν] : PyToValue (PyDict κ ν) where
  toValue d := .dict (d.toPairs.map fun (k, v) => (toValue k, toValue v))

instance [PyToValue κ] [PyToValue ν] : CoeHead (PyDict κ ν) PyAny := ⟨toValue⟩

/-- A boxed dict reads back as a `PyDict` in its insertion order, as `pyUnbox` reads one back as a
`Std.HashMap` (`PyAPI/PyAny.lean`), so `inner: Dict[str, Any] = p["a"]` unboxes to the type the
annotation emits. Any other boxed value is a `TypeError`. -/
instance [PyUnbox κ] [PyUnbox ν] : PyUnbox (PyDict κ ν) where
  unbox
    | .dict kvs => PyDict.ofList (kvs.map fun (k, v) => (pyUnbox k, pyUnbox v))
    | v => PastaLean.pyPanic s!"TypeError: expected dict, got {v.typeName}"

end PastaLean
