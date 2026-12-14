import PastaLean.Imports
import PastaLean.PyAPI.CommonProtocols.Iterable
import PastaLean.PyAPI.CommonProtocols.SetItem

namespace PastaLean

/-- What `dict(...)` and `dict.update(...)` accept: a mapping or an iterable of key/value pairs.
Mapping instances outrank the low-priority iterable one, so pair-keyed dicts copy as mappings. -/
class PyDictSource (γ : Type) (α β : outParam Type) where
  toPairs : γ → List (α × β)

instance (priority := low) {γ α β : Type} [PyIterable γ (α × β)] : PyDictSource γ α β where
  toPairs src := pyIter src

instance {α β : Type} [BEq α] [Hashable α] : PyDictSource (Std.HashMap α β) α β where
  toPairs m := m.toList

/-- Python `dict(source)`: build a hash map from a mapping (a copy) or from an iterable of key/value
pairs (e.g. `dict(zip(keys, values))`). Later duplicate keys overwrite earlier ones, matching Python. -/
def pyDict {γ α β : Type} [PyDictSource γ α β] [BEq α] [Hashable α] (src : γ) :
    Std.HashMap α β :=
  Std.HashMap.ofList (PyDictSource.toPairs src)

/-- Concrete dictionary implementation for Python-style `items()`. -/
def pyDictItems [BEq α] [Hashable α] : Std.HashMap α β → List (α × β)
  | m => m.toList

/-- For `dict.keys()`, return the list of keys. -/
def pyDictKeys [BEq α] [Hashable α] : Std.HashMap α β → List α
  | m => m.toList.map (fun (k, _) => k)

/-- For `dict.values()`, return the list of values. -/
def pyDictValues [BEq α] [Hashable α] : Std.HashMap α β → List β
  | m => m.toList.map (fun (_, v) => v)

/-- For `dict.clear()`, return an empty map. -/
def pyDictClear [BEq α] [Hashable α] (_ : Std.HashMap α β) : Std.HashMap α β :=
  {}

/--
For `dict.pop(key, default)`, return the value associated with the key (or the
default if missing) together with the updated map.
-/
def pyDictPop [BEq α] [Hashable α] (m : Std.HashMap α β) (key : α) (default : Option β := none) : (Option β × Std.HashMap α β) :=
  match m.get? key with
  | some value => (some value, m.erase key)
  | none => (default, m)

def pyDictUpdate [BEq α] [Hashable α] (m : Std.HashMap α β) (updates : List (α × β)) : Std.HashMap α β :=
  updates.foldl (fun acc (k, v) => acc.insert k v) m

/-- Read-only key lookup, the primitive behind `d.get(key)` and `d.setdefault(key, default)`, over any
dict-like container. The key and value types are `outParam`s of the container, as for `PySetItem`, so
`pyGetD d k v` fixes `k` and `v` from `d` alone. `Std.HashMap` is covered here; `PyDict` and
`PyDefaultDict` add their instances beside their definitions. -/
class PyMapGet (δ : Type) (κ ν : outParam Type) where
  get? : δ → κ → Option ν

instance [BEq κ] [Hashable κ] : PyMapGet (Std.HashMap κ ν) κ ν where
  get? m k := m.get? k

/-- The dict after `d.setdefault(key, default)`: inserts `default` only when `key` is absent. The
value it returns (`d[key]` or `default`) is `pyGetD`, so codegen pairs this rest with that value. Works
on any dict-like container with a lookup and an item store (`Std.HashMap`, `PyDict`, `PyDefaultDict`). -/
def pyDictSetdefaultRest {δ κ ν : Type} [PyMapGet δ κ ν] [PySetItem δ κ ν]
    (m : δ) (key : κ) (default : ν) : δ :=
  match PyMapGet.get? m key with
  | some _ => m
  | none => pySetItem m key default

/-- Containers whose `update(pairs)` stores each pair as `d[k] = v`: `Std.HashMap` here and `PyDict`
beside its definition. `PyDefaultDict` has no instance: it is also the type of a `Counter`, whose
`update` adds counts instead of storing values, and the type cannot tell the two apart. `.update` on
it stays a compile error. The key and value types are `outParam`s, so the pairs of a literal list
take the dict's types. The public `pyUpdate` is the `PyUpdate` protocol
(`CommonProtocols/Update.lean`); its `PyDict` instance stores through this class. -/
class PyDictUpdate (δ : Type) (κ ν : outParam Type) where
  update : δ → List (κ × ν) → δ

instance [BEq κ] [Hashable κ] : PyDictUpdate (Std.HashMap κ ν) κ ν where
  update m updates := pyDictUpdate m updates

/--
Optional form of `dict.get(key)`.

When the key is missing and no default is supplied, Python returns `None`, so the
natural Lean model is `Option β`.
-/
def pyDictGetOpt? [BEq α] [Hashable α] (m : Std.HashMap α β) (key : α) : Option β :=
  match m.get? key with
  | some value => some value
  | none => none

/--
Defaulted form of `dict.get(key, default)`.

When a default is supplied, Python returns a plain value, not an optional wrapper.
-/
def pyDictGetD [BEq α] [Hashable α] (m : Std.HashMap α β) (key : α) (default : β) : β :=
  match m.get? key with
  | some value => value
  | none => default

/--
Result of `d.get(key)`: a stored `None` reads as missing, so `Option (Option T)` becomes `Option T`.
-/
class PyDictGetResult (β : Type) (ρ : outParam Type) where
  ofGet : Option β → ρ

instance (priority := low) {β : Type} : PyDictGetResult β (Option β) := ⟨id⟩

instance {β : Type} : PyDictGetResult (Option β) (Option β) := ⟨Option.join⟩

/-- Public runtime surface for Python `get(key)`, over any dict-like container (`PyMapGet`). A
stored `None` reads as a missing key (`PyDictGetResult`). -/
def pyGetOpt? {δ κ ν ρ : Type} [PyMapGet δ κ ν] [PyDictGetResult ν ρ] (m : δ) (key : κ) : ρ :=
  PyDictGetResult.ofGet (PyMapGet.get? m key)

/-- Public runtime surface for Python `get(key, default)`, over any dict-like container (`PyMapGet`). -/
def pyGetD {δ κ ν : Type} [PyMapGet δ κ ν] (m : δ) (key : κ) (default : ν) : ν :=
  match PyMapGet.get? m key with
  | some value => value
  | none => default


theorem pyDict_length_eq_items_length [BEq α] [EquivBEq α] [Hashable α] [LawfulHashable α](m : Std.HashMap α β) :
  m.size = (pyDictItems m).length := by
    simp only [pyDictItems, Std.HashMap.length_toList]

theorem pyDict_keys_length_eq_items_length [BEq α] [EquivBEq α] [Hashable α] [LawfulHashable α](m : Std.HashMap α β) :
  (pyDictKeys m).length = (pyDictItems m).length := by
    simp only [pyDictKeys, Std.HashMap.map_fst_toList_eq_keys, Std.HashMap.length_keys,
      pyDictItems, Std.HashMap.length_toList]

theorem pyDict_values_length_eq_items_length [BEq α] [EquivBEq α] [Hashable α] [LawfulHashable α](m : Std.HashMap α β) :
  (pyDictValues m).length = (pyDictItems m).length := by
    simp only [pyDictValues, List.length_map, Std.HashMap.length_toList, pyDictItems]

theorem pyDict_keys_length_eq_values_length [BEq α] [EquivBEq α] [Hashable α] [LawfulHashable α](m : Std.HashMap α β) :
  (pyDictKeys m).length = (pyDictValues m).length := by
    simp only [pyDict_keys_length_eq_items_length, pyDict_values_length_eq_items_length]

-- #eval do
--   let myMap : Std.HashMap String Nat := {}

--   -- Inserting values
--   let updatedMap := myMap.insert "apple" 1
--   let updatedMap2 := updatedMap.insert "banana" 2
--   pyDictGetOpt? updatedMap2 "apple" -- some 1

--   pyItems updatedMap2 -- [("apple", 1), ("banana", 2)]

-- #check List.length_foldr_permutationsAux2

end PastaLean
