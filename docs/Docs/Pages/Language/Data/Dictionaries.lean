import VersoManual
import PastaLean
import Libraries
import Docs.Shared

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PastaLean
open Site
open Std.Do

set_option linter.unusedVariables false
set_option verso.code.warnLineLength 500

namespace Docs.Pages.Language.Data.Dictionaries

#doc (Manual) "Dictionaries" =>
%%%
tag := "data-dictionaries"
%%%

A Python `dict` becomes `Std.HashMap`, keyed by one type and valued by another, rebuilt rather
than mutated on every write.

# Example

```python
def tally(words: list[str]) -> dict[str, int]:
    counts = {}
    for word in words:
        if word in counts:
            counts[word] = counts[word] + 1
        else:
            counts[word] = 1
    return counts


def lookup(counts: dict[str, int], word: str) -> int:
    return counts[word]
```

```lean
def tally := fun (words : List String) ↦
  Id.run
    (do
      let mut counts : Std.HashMap String Int := Std.HashMap.ofList []
      for word in (PastaLean.pyIter words) do
        if h_1 : PastaLean.pyContains counts word then
          counts := PastaLean.pySetItem counts word (counts⦋word⦌ +ₚ (1 : Int))
        else
          counts := PastaLean.pySetItem counts word (1 : Int)
      return counts)

def lookup := fun (counts : Std.HashMap String Int) ↦ fun (word : String) ↦ counts⦋word⦌
```

The guard `word in counts` is what keeps `tally` free of the `KeyError` panic: the read
`counts⦋word⦌` happens only on the branch where membership already holds, which is also the
shape a proof about this function would need.

# What happens

`dict[str, int]` becomes `Std.HashMap String Int`. The key type must satisfy `BEq` and
`Hashable`, which the types Python allows as keys do. An empty literal `{}` becomes
`Std.HashMap.ofList []`, with the element types supplied by the annotation on the binder.

## Reading, writing and deleting

Reading emits the same bracket notation as a list, `counts⦋word⦌`, because
{name}`PastaLean.pyGetItem` is one protocol with an instance per container.

```leanRaw
/-- Dictionaries index by key; a missing key panics with a `KeyError`, matching Python's
strict `d[k]` (use `d.get(k, default)` for the non-raising form). -/
instance {κ ν : Type} [BEq κ] [Hashable κ] [Inhabited ν] : PyGetItem (Std.HashMap κ ν) κ ν where
  getItem m k :=
    match m.get? k with
    | some v => v
    | none => PastaLean.pyPanic "KeyError"

/-- Dictionaries support item assignment as insert/overwrite. -/
instance {κ ν : Type} [BEq κ] [Hashable κ] : PySetItem (Std.HashMap κ ν) κ ν where
  setItem m k v := m.insert k v

/-- `del d[k]` removes the key from a dictionary; a missing key raises `KeyError`, as in
CPython. -/
instance {κ ν : Type} [BEq κ] [Hashable κ] : PyDelItem (Std.HashMap κ ν) κ where
  delItem m k := if m.contains k then m.erase k else PastaLean.pyPanic "KeyError"
```

Writing emits {name}`PastaLean.pySetItem`, whose result is rebound to the variable, so
`counts[word] = n` is an assignment to `counts` as a whole. Membership is
{name}`PastaLean.pyContains`, and iterating a dictionary ranges over its keys, matching Python's
default.

## The non-raising reads

`PastaLean/PyAPI/Dicts.lean` holds the dictionary surface. `d.get(k)` with no default becomes
`pyGetOpt?`, which returns `Option ν`, because Python returns `None` there;
`d.get(k, default)` becomes {name}`PastaLean.pyGetD`, which returns a plain `ν`. Two functions
rather than one keep the result type honest, so a caller of the defaulted form never unwraps an
`Option` that cannot be `none`.

`d.setdefault(k, v)` is split the same way `pop` is split, since it both returns a value and
changes the map.

```leanRaw
/-- The map after `d.setdefault(key, default)`: inserts `default` only when `key` is absent. The
value it returns (`d[key]` or `default`) is `pyGetD`, so codegen pairs this rest with that value. -/
def pyDictSetdefaultRest [BEq α] [Hashable α] (m : Std.HashMap α β) (key : α) (default : β) : Std.HashMap α β :=
  match m.get? key with
  | some _ => m
  | none => m.insert key default

def pyDictPop [BEq α] [Hashable α] (m : Std.HashMap α β) (key : α) (default : Option β := none) : (Option β × Std.HashMap α β) :=
  match m.get? key with
  | some value => (some value, m.erase key)
  | none => (default, m)
```

`items`, `keys` and `values` go through the protocols in
`PastaLean/PyAPI/CommonProtocols/Mapping.lean` — {name}`PastaLean.pyItems`,
{name}`PastaLean.pyKeys` and {name}`PastaLean.pyAnys`, the last named for the class `PyAnys`
rather than for the Python method. Each returns a list, so a `for k, v in d.items()` loop is an
ordinary loop over a `List (κ × ν)`. `PastaLean/PyAPI/Dicts.lean` proves the size relations
between them: `pyDict_length_eq_items_length`, `pyDict_keys_length_eq_items_length`,
`pyDict_values_length_eq_items_length` and `pyDict_keys_length_eq_values_length`.

## The guarantee that is not preserved

CPython has kept dictionaries in insertion order since version 3.7, and `Std.HashMap` does not.
A program that reads a value by key behaves identically; a program that prints a dictionary, or
iterates it and depends on the order it sees, may differ. A dict comprehension builds through
`Std.HashMap.ofList`, where a repeated key keeps the later value as Python does, so duplicate
handling survives even though order does not.

# Why it is this way

A dictionary is a finite map, and `Std.HashMap` is the finite map Lean's standard library ships,
with the lemmas about `insert`, `get?` and `contains` already proved. Defining a new one would
mean reproving them.

Making a missing key panic rather than return a default is a choice about honesty. A default
would turn a `KeyError` into a wrong answer that the program carries silently to its output, and
a proof about the function would then be a proof about behaviour CPython never exhibits.
`pyPanic` records the error kind, so the refutation search can report a key error as an error.

Insertion order is the guarantee that was given up, and it was given up for the lemma library.
An insertion-ordered map would have to pair a hash index with an order list and keep the two in
step, and every proof about a lookup would then carry that invariant. Sets took the opposite
decision, because their iteration order is observed more often than their proofs are written,
and {lean}`PastaLean.PySet` keeps an explicit order alongside its index for that reason.
