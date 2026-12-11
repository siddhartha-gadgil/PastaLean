import PastaLean.Imports
import PastaLean.PyAPI.PyPanic

namespace PastaLean

/-- Concrete list implementation for Python-style `append`. -/
def pyListAppend : List α → α → List α
  | lst, elem => lst ++ [elem]

/--
Public runtime surface for Python `append`. Stays monomorphic on `List` so an untyped receiver (a
nested helper's threaded accumulator, `fun ans ↦ … pyAppend ans v`) unifies to `List` — a protocol
would leave the container a stuck metavariable. The runnable twin's `Array` append is dispatched in
codegen (`pyArrayAppend`, emitted for an `array_ok`-stamped receiver), not by instance resolution.
-/
def pyAppend : List α → α → List α :=
  pyListAppend

/--
Concrete list implementation for Python-style `pop(index)`.

If the index is out of bounds, return the provided default and leave the list unchanged.
-/
def pyListPop (xs : List α) (idx : Int) (default : Option α := none) : (Option α × List α) :=
  if 0 <= idx then
    let natIdx := idx.toNat
    if hUpper : natIdx < xs.length then
      let value := xs.get ⟨natIdx, hUpper⟩
      (some value, xs.eraseIdx natIdx)
    else
      (default, xs)
  else
    (default, xs)

/--
API for `list.extend()` which concatenates two lists.
-/
def pyListExtend (xs : List α) (ys : List α) : List α :=
  xs ++ ys

/-- Public runtime surface for Python `extend()` (monomorphic on `List`; `Array` extend is emitted as
`pyArrayExtend` in codegen — see `pyAppend`). -/
def pyExtend : List α → List α → List α :=
  pyListExtend

/--
API for `list.index()` which returns the index of the first occurrence of the given
element in the list, or raises at runtime when the element is missing.
-/
def pyListIndex [DecidableEq α] (xs : List α) (elem : α) : Int :=
  match xs.findIdx? (fun x => x = elem) with
  | some idx => idx
  | none => panic! s!"ValueError: Element is not in list"

/-- API for `list.remove(elem)`: drop the FIRST equal element. Python raises `ValueError` when the
element is absent. -/
def pyListRemove [DecidableEq α] (xs : List α) (elem : α) : List α :=
  match xs.findIdx? (fun x => x = elem) with
  | some idx => xs.eraseIdx idx
  | none => pyPanic "ValueError: list.remove(x): x not in list"

def pyListFind [DecidableEq α] (xs : List α) (elem : α) : Int :=
  match xs.findIdx? (fun x => x = elem) with
  | some idx => idx
  | none => -1

/--
API for `list.count(elem)` which returns the number of occurrences of the given element in the list.
-/
def PyListCount [DecidableEq α] (xs : List α) (elem : α) : Nat :=
  xs.count elem

/-- Public runtime surface for Python `count()`. -/
def pyListCount [DecidableEq α] : List α → α → Int :=
  fun xs elem => ((PyListCount xs elem) : Int)

def pyListReverse (xs : List α) : List α :=
  xs.reverse

/-- Public runtime surface for Python `reverse()`. -/
def pyReverse : List α → List α :=
  pyListReverse

/-- Public runtime surface for Python `clear()`. -/
def pyListClear (_ : List α) : List α :=
  []

/-- API runtime surface for Python `insert()`. -/
def pyListInsert (xs : List α) (idx : Int) (elem : α) : List α :=
  if 0 <= idx then
    let natIdx := idx.toNat
    if natIdx <= xs.length then
      xs.take natIdx ++ [elem] ++ xs.drop natIdx
    else
      xs ++ [elem]
  else
    -- Python prepends when given a negative index
    [elem] ++ xs

/-- Public runtime surface for Python `insert()`. -/
def pyInsert : List α → Int → α → List α :=
  pyListInsert

/-- Python `.copy()` (lists and dicts). These are immutable values in this runtime, so a
shallow copy is the value itself. -/
def pyCopy {α : Type} (x : α) : α := x

/-- Python slice assignment `xs[start:stop] = repl`: replace the `start:stop` segment with
`repl` (which may differ in length). Bounds follow Python slice semantics (negative indices
count from the end; `none` means the list edge), matching `pyListSlice`. -/
def pySliceSet {α : Type} (xs : List α) (start stop : Option Int) (repl : List α) : List α :=
  let len := xs.length
  let s : Nat := match start with
    | some i => if i < 0 then (max 0 (len + i)).toNat else min len i.toNat
    | none => 0
  let e : Nat := match stop with
    | some i => if i < 0 then (max 0 (len + i)).toNat else min len i.toNat
    | none => len
  let e := max s e
  xs.take s ++ repl ++ xs.drop e

/-- Walk the extended-slice target indices `i, i+st, …` (while `< e`), writing successive `repl`
elements. Stops when `repl` runs out or the next index leaves the list. -/
private def sliceSetStepAux {α : Type} (arr : Array α) (i e st : Int) : List α → Array α
  | [] => arr
  | v :: rest =>
      if i ≥ 0 ∧ i < e ∧ i.toNat < arr.size then
        sliceSetStepAux (arr.set! i.toNat v) (i + st) e st rest
      else arr

/-- Python extended slice assignment `xs[start:stop:step] = repl` for a positive `step` (the common
`xs[::2] = …` / `xs[1::2] = …`): overwrite `xs[start], xs[start+step], …` with `repl` in order. A
non-positive step is left unmodelled (returns `xs` unchanged). -/
def pySliceSetStep {α : Type} (xs : List α) (start stop step : Option Int) (repl : List α) : List α :=
  let st := step.getD 1
  if st ≤ 0 then xs
  else
    let n : Int := xs.length
    let clamp (b : Int) : Int := let v := if b < 0 then b + n else b; max 0 (min v n)
    let s := clamp (start.getD 0)
    let e := clamp (stop.getD n)
    (sliceSetStepAux xs.toArray s e st repl).toList


theorem pyListReverse_involution (xs : List α) : pyReverse (pyReverse xs) = xs := by
  unfold pyReverse pyListReverse
  apply List.reverse_reverse

theorem pyAppend_length_increase_one : ∀ (xs : List α) (elem : α), (pyAppend xs elem).length = xs.length + 1
  | [], elem => by simp [pyAppend, pyListAppend]
  | x :: xs, elem => by simp [pyAppend, pyListAppend]

theorem pyListExtend_length (xs ys : List α) : (pyListExtend xs ys).length = xs.length + ys.length := by
  grind only [pyListExtend, = List.length_append]

theorem pyListPop_length_decrease_one (xs : List α) (idx : Int) (h : 0 <= idx) (h' : (idx.toNat) < xs.length) :
  pyListPop xs idx none|>.2.length = xs.length - 1 := by
  grind only [pyListPop, = List.length_eraseIdx]

theorem pyListCount_increase_one [DecidableEq α] (xs : List α) (elem : α) :
  pyListCount (pyListAppend xs elem) elem = pyListCount xs elem + 1 := by
    grind only [pyListCount, pyListAppend, PyListCount, = List.count_append, = List.count_cons,
      = List.count_nil]

theorem pyListCount_extend [DecidableEq α] (xs ys : List α) (elem : α) :
  pyListCount (pyListExtend xs ys) elem = pyListCount xs elem + pyListCount ys elem := by
    grind only [pyListExtend, pyListCount, PyListCount, = List.count_append]

theorem pyInsert_length_increase_one (xs : List α) (idx : Int) (elem : α) :
  (pyInsert xs idx elem).length = xs.length + 1 := by
    unfold pyInsert pyListInsert
    split_ifs with h1
    grind only [= List.length_append, = List.cons_append, = List.length_drop, = List.length_take,
      = List.length_cons, = List.length_nil, = min_def, usr List.append_assoc]
    grind only [= List.length_append, = List.cons_append, = List.length_cons]

theorem pyInsert_eq_append (xs : List α) (idx : Int) (elem : α) (h : idx >= xs.length) :
  pyInsert xs idx elem = pyAppend xs elem := by
    unfold pyInsert pyListInsert
    simp
    by_cases eq1 : idx < 0
    · grind
    · simp_all only [ge_iff_le, not_lt, ↓reduceIte]
      split
      next h_1 => by_cases eq2 : idx = xs.length
                  · simp [eq2, pyAppend, pyListAppend]
                  · grind
      next h_1 =>
        simp_all only [not_le]
        rfl

/-! ### `collections.deque` operations

A deque is `List`-backed, so `len`/iteration/indexing/`append`/`pop` reuse the list protocols.
Only the left-end operations need their own helpers. -/

/-- `deque.appendleft(x)`: `pyAppendLeft [2, 3] 1 = [1, 2, 3]`. -/
def pyAppendLeft (xs : List α) (x : α) : List α := x :: xs

/-- `deque.extendleft(ys)`: each element of `ys` is pushed on the left in turn, so the result is
`ys` reversed in front of `xs` — `pyExtendLeft [3, 4] [2, 1] = [1, 2, 3, 4]`. -/
def pyExtendLeft (xs : List α) (ys : List α) : List α := ys.reverse ++ xs

/-- The element `deque.popleft()` returns: the head, or `default` when empty. -/
def pyPopLeftValue [Inhabited α] (xs : List α) : α := xs.headD default

/-- The deque after `popleft()` removes its head. -/
def pyPopLeftRest (xs : List α) : List α := xs.tail

end PastaLean
