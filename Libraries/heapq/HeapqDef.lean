import PastaLean.PyAPI
import Libraries.heapq.Converted

/-!
Runs `Converted` on element ranks; exact when `compare` is a total preorder matching Python's `<`.
-/

namespace Libraries.heapq

open PastaLean

variable {α : Type} [Ord α] [Inhabited α]

/-- The rank and the slot of each element of `xs`, in the order of `xs`, and the elements of each
rank in slot order. -/
private def rankSlots (xs : List α) : List (Nat × Nat) × Array (Array α) :=
  let sorted := ((List.range xs.length).zip xs).mergeSort (fun p q => (compare p.2 q.2).isLE)
  -- Walk the sorted elements, opening a class whenever the value changes; `placed` collects
  -- `(index in xs, rank, slot)`.
  let step := fun (acc : Array (Array α) × List (Nat × Nat × Nat)) (p : Nat × α) =>
    let (classes, placed) := acc
    match classes.back? with
    | some top =>
        if compare p.2 top[0]! == Ordering.eq then
          (classes.pop.push (top.push p.2), (p.1, classes.size - 1, top.size) :: placed)
        else
          (classes.push #[p.2], (p.1, classes.size, 0) :: placed)
    | none => (classes.push #[p.2], (p.1, 0, 0) :: placed)
  let (classes, placed) := sorted.foldl step (#[], [])
  ((placed.mergeSort (fun a b => (compare a.1 b.1).isLE)).map (·.2), classes)

/-- An element's stand-in for run `j`: its rank, boxed as a `float` when bit `j` of its slot is set
and as an `int` otherwise. -/
private def boxRank (j : Nat) (rs : Nat × Nat) : PyAny :=
  let r : Int := rs.1
  if (rs.2 / 2 ^ j) % 2 == 1 then .float (r : Rat) else .int r

/-- The rank a stand-in carries, and the bit its box records. -/
private def unboxRank : PyAny → Nat × Nat
  | .float q => (q.num.natAbs, 1)
  | .int n => (n.natAbs, 0)
  | _ => (0, 0)

/-- Run `op` once per slot bit and read back, at each position of the result, the rank and the slot
of the element there. Every run makes the same moves, so run `j` supplies bit `j`. -/
private def runOnRanks (op : List PyAny → List PyAny) (rs : List (Nat × Nat)) (runs : Nat) :
    List (Nat × Nat) :=
  (List.range runs).tail.foldl
    (fun acc j =>
      List.zipWith (fun (a : Nat × Nat) (o : Nat × Nat) => (a.1, a.2 + o.2 * 2 ^ j))
        acc ((op (rs.map (boxRank j))).map unboxRank))
    ((op (rs.map (boxRank 0))).map unboxRank)

/-- Run `op` on the stand-in for `xs` and read the result back as elements of `xs`. -/
private def onRanks (op : List PyAny → List PyAny) (xs : List α) : List α :=
  let (rs, classes) := rankSlots xs
  let widest := classes.foldl (fun m c => max m c.size) 1
  let runs := Nat.log2 (widest - 1) + 1
  (runOnRanks op rs runs).map fun (r, s) => ((classes[r]?).bind (fun c => c[s]?)).getD default

/-- `onRanks` for a `Converted` function that returns `(value, heap)`. -/
private def onRanksPair (op : List PyAny → PyAny × List PyAny) (xs : List α) : α × List α :=
  match onRanks (fun e => let p := op e; p.1 :: p.2) xs with
  | v :: rest => (v, rest)
  | [] => (default, [])

/-- Call `f` with a stand-in heap and the stand-in item appended after it. -/
private def withLast {β : Type} [Inhabited β] (f : List PyAny → PyAny → β) (e : List PyAny) : β :=
  match e.reverse with
  | v :: rest => f rest.reverse v
  | [] => default

/-- `heapq.heapify(x)`: the list after the call. -/
def pyHeapify (xs : List α) : List α :=
  onRanks (fun e => (Converted.heapify e : List PyAny)) xs

/-- `heapq.heappush(heap, item)`: the heap after the call. -/
def pyHeappush (h : List α) (x : α) : List α :=
  onRanks (withLast fun e v => (Converted.heappush e v : List PyAny)) (h ++ [x])

/-- The value `heapq.heappop(heap)` returns: the element default on an empty heap, with no error. -/
def pyHeappopVal (h : List α) : α :=
  (onRanksPair (fun e => (Converted.heappop e : PyAny × List PyAny)) h).1

/-- The heap after `heapq.heappop(heap)`. -/
def pyHeappopRest (h : List α) : List α :=
  (onRanksPair (fun e => (Converted.heappop e : PyAny × List PyAny)) h).2

/-- The value `heapq.heapreplace(heap, item)` returns: `item` on an empty heap, with `IndexError` on stderr. -/
def pyHeapreplaceVal (h : List α) (x : α) : α :=
  (onRanksPair (withLast fun e v => (Converted.heapreplace e v : PyAny × List PyAny)) (h ++ [x])).1

/-- The heap after `heapq.heapreplace(heap, item)`. -/
def pyHeapreplaceRest (h : List α) (x : α) : List α :=
  (onRanksPair (withLast fun e v => (Converted.heapreplace e v : PyAny × List PyAny)) (h ++ [x])).2

/-- The value `heapq.heappushpop(heap, item)` returns. -/
def pyHeappushpopVal (h : List α) (x : α) : α :=
  (onRanksPair (withLast fun e v => (Converted.heappushpop e v : PyAny × List PyAny)) (h ++ [x])).1

/-- The heap after `heapq.heappushpop(heap, item)`. -/
def pyHeappushpopRest (h : List α) (x : α) : List α :=
  (onRanksPair (withLast fun e v => (Converted.heappushpop e v : PyAny × List PyAny)) (h ++ [x])).2

/-- `heapq.nsmallest(n, iterable)`. A count of zero or less gives `[]`, as in CPython. -/
def pyNsmallest {β : Type} [PyIterable β α] (n : Int) (xs : β) : List α :=
  (pySortBy id false xs).take n.toNat

/-- `heapq.nlargest(n, iterable)`. -/
def pyNlargest {β : Type} [PyIterable β α] (n : Int) (xs : β) : List α :=
  (pySortBy id true xs).take n.toNat

/-- `heapq.nsmallest(n, iterable, key=key)`. Only the keys are compared, as in CPython. -/
def pyNsmallestKey {β γ δ : Type} [PyIterable β δ] [Ord γ] (n : Int) (xs : β) (key : δ → γ) :
    List δ :=
  (pySortBy key false xs).take n.toNat

/-- `heapq.nlargest(n, iterable, key=key)`. Only the keys are compared, as in `pyNsmallestKey`. -/
def pyNlargestKey {β γ δ : Type} [PyIterable β δ] [Ord γ] (n : Int) (xs : β) (key : δ → γ) :
    List δ :=
  (pySortBy key true xs).take n.toNat

end Libraries.heapq
