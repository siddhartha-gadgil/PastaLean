import PastaLean.Imports
import PastaLean.PyAPI.CommonProtocols.Iterable

namespace PastaLean

/-- What `dict(...)` and `dict.update(...)` accept: another mapping, or an iterable of key/value pairs
(`[(k, v), …]`, `zip(ks, vs)`). The mapping instance is declared later and at default priority, so a
dict whose keys are themselves pairs still copies as a mapping, not as its key iteration. -/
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

/-- The map after `d.setdefault(key, default)`: inserts `default` only when `key` is absent. The
value it returns (`d[key]` or `default`) is `pyGetD`, so codegen pairs this rest with that value. -/
def pyDictSetdefaultRest [BEq α] [Hashable α] (m : Std.HashMap α β) (key : α) (default : β) : Std.HashMap α β :=
  match m.get? key with
  | some _ => m
  | none => m.insert key default

/-- Public runtime surface for Python `update()`: the pairs of a mapping or of an iterable of pairs are
inserted in order, later keys winning. -/
def pyUpdate {γ α β : Type} [BEq α] [Hashable α] [PyDictSource γ α β] (m : Std.HashMap α β)
    (updates : γ) : Std.HashMap α β :=
  pyDictUpdate m (PyDictSource.toPairs updates)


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

/-- Public runtime surface for Python `get(key)`. -/
def pyGetOpt? [BEq α] [Hashable α] (m : Std.HashMap α β) (key : α) : Option β :=
  pyDictGetOpt? m key

/-- Public runtime surface for Python `get(key, default)`. -/
def pyGetD [BEq α] [Hashable α] (m : Std.HashMap α β) (key : α) (default : β) : β :=
  pyDictGetD m key default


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
