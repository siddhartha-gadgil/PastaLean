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

namespace Docs.Pages.Language.Data.Tuples

#doc (Manual) "Tuples" =>
%%%
tag := "data-tuples"
%%%

A Python tuple becomes a Lean product, so each position keeps its own type; what a product
cannot do is answer an index whose value is not known when the Lean is generated.

# Example

```python
def divide(total: int, count: int) -> tuple[int, int]:
    quotient, remainder = total // count, total % count
    return (quotient, remainder)


def label(entry: tuple[str, int]) -> str:
    return entry[0] + str(entry[1])
```

```lean
def divide := fun (total : Int) ↦ fun (count : Int) ↦
  let quotient := (PastaLean.pyFloorDiv total count : Int)
  let remainder := (total %ₚ count : Int)
  (quotient, remainder)

def label := fun (entry : String × Int) ↦ Prod.fst entry +ₚ PastaLean.pyStr (Prod.snd entry)
```

Both twins of these functions are identical, since neither touches a float or a sequence whose
backing could differ.

# What happens

`tuple[str, int]` becomes `String × Int`. Longer tuples nest to the right:
`tuple[int, int, str]` is `Int × Int × String`, which is `Int × (Int × String)`. A tuple literal
in expression position emits Lean's own `(a, b)` notation, which builds the same product.

## Static projection

The gap is in indexing. Python's `t[i]` is one operation whatever `i` is, since a tuple is a
sequence and `i` is only a number. A Lean product has no such operation: `Prod.fst` and
`Prod.snd` are different functions with different result types, and choosing between them is a
question about the index's *value*. For a literal index the generator answers it in
`PastaLean/PyGens/Core/Subscript.lean`, descending with `Prod.snd` as many times as the index
says and then taking `Prod.fst` unless the slot is the last one — so `entry[1]` of a
`tuple[int, int, str]` is `Prod.fst (Prod.snd entry)`, while `entry[1]` of a pair is
`Prod.snd entry`.

Static projection also needs the arity, which a tuple literal carries and a name bound to a
tuple carries when type inference stamped it. Without it the generator assumes the indexed slot
is not the last, which is correct for every slot but that one.

`len` does not need the generator's help, because the arity is recoverable from the type.

```leanRaw
/-- The number of slots in the right-nested product an n-tuple is. Length does not depend on the
element types, so this counts structurally rather than going through `PyIterable`, and a
heterogeneous tuple is measurable even though it is not iterable. -/
class PyTupleArity (α : Type) where
  arity : Nat

/-- The recursive case must out-prioritise the pair base and must require a PRODUCT tail, or
`(a, (b, c))` would match the base and measure 2. -/
instance (priority := 1100) {α β γ : Type} [t : PyTupleArity (β × γ)] :
    PyTupleArity (α × (β × γ)) where
  arity := 1 + t.arity

instance {α β : Type} : PyTupleArity (α × β) where
  arity := 2

/-- Tuples use their slot count as Python length: `len((1, 2, 3))` is 3, not 2. -/
instance {α β : Type} [t : PyTupleArity (α × β)] : PyLen (α × β) where
  pyLen _ := t.arity
```

## A variable index

For a variable index there is no answer to give. The generator emits the ordinary `entry⦋i⦌`,
which dispatches through {name}`PastaLean.pyGetItem`, and the instance behind it exists only for
a product whose positions all share one type: it is defined through the
{lean}`PastaLean.PyIterable` flattening to a list, and a list has a single element type. Over a
heterogeneous tuple that term does not elaborate. The failure surfaces as an unresolved instance
when the generated Lean is checked, not as a message from the transpiler, because nothing is
wrong with the syntax — the type that would make it meaningful does not exist.

## Homogeneous tuples and the product-tail rule

The flattening that makes the uniform path available is a pair of instances, and its recursive
case carries a restriction that is worth reading.

```leanRaw
instance : PyIterable (α × α) α where
  toPyList p := [p.1, p.2]

/-- A homogeneous n-tuple `(a, b, c, …)` is the nested product `α × (α × …)`; iterate it by prepending
the head to the iterated tail. A heterogeneous tuple (`(int, str)`) has no `PyIterable` for its tail, so
it is left un-iterable. The tail must be a PRODUCT: an unconstrained `β` also matches `String`, whose
own `PyIterable` then splits the last element into characters (`("ab", "cd")` iterating as
`["ab", "c", "d"]`). -/
instance [inst : PyIterable (β × γ) α] : PyIterable (α × (β × γ)) α where
  toPyList p := p.1 :: inst.toPyList p.2
```

`PyContains` and `PySort` are built the same way and carry the same restriction for the same
reason: an unconstrained tail would match `String`, and membership on a tuple of strings would
quietly become a substring test, answering true for `"" in ("ALLOW", "DENY")`.

Comparison needs an instance Lean does not provide, since Python orders tuples
lexicographically while Lean's `<` on a product is the product order.

```leanRaw
/-- Lexicographic ordering on pairs, matching Python's tuple comparison (compare first
components, break ties by the second). This makes `sorted`/`min`/`max`/`<` over tuples — e.g.
`sorted(zip(a, b))` — resolve, since Lean provides no default `Ord` on `α × β`. -/
instance instPyOrdProd [Ord α] [Ord β] : Ord (α × β) where
  compare p q := match compare p.1 q.1 with
    | Ordering.eq => compare p.2 q.2
    | o => o
```

## Unpacking

Tuple assignment on the left of `=` unpacks rather than building a product. The example's
`quotient, remainder = total // count, total % count` becomes two separate `let` bindings,
because the pair that Python builds and immediately destructures has no reason to exist in the
output. Unpacking a value that is not a literal tuple goes through
{name}`PastaLean.pyUnpack2`, which raises Python's own `ValueError` when the iterable has the
wrong length.

# Why it is this way

A tuple is the one Python container whose shape is static. Its length is written in the source,
its positions are indexed by literals, and nothing may be appended to it. That is exactly the
shape of a product type, so the translation loses nothing: `String × Int` is as precise as
`tuple[str, int]`, and Lean checks the arity for free.

The alternative would be to translate every tuple to a list, as lists and tuples are both
sequences. It fails on heterogeneity. `("ada", 3)` as a list would need one element type
covering both members, which means `PyAny` and a cast at every use, so
`entry[0] + str(entry[1])` would carry two dynamic unwrappings that the product form does not
need. Losing static types at the one place Python supplies them would be a poor trade.

Projecting at generation time rather than at run time follows from the same fact. `Prod.fst` and
`Prod.snd` have the precise type of the slot they select, whereas a uniform `pyGetItem` would
need a result type that does not depend on the index value, which a heterogeneous product cannot
offer. Where the positions do agree, the uniform path is available again, and that is the case
the `PyIterable` flattening serves.
