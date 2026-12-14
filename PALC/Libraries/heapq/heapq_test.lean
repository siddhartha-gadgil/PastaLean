import PastaLean
import Libraries.heapq.HeapqDef

/-!
Expected layouts are CPython's; for ties they were traced through `_siftdown` and `_siftup`.
-/

open PastaLean
open Libraries.heapq

private def ints : List Int := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0]

#guard pyHeapify ints == [0, 1, 3, 2, 5, 4, 7, 9, 6, 8]

#guard ints.foldl pyHeappush [] == [0, 1, 4, 3, 2, 8, 5, 9, 6, 7]

#guard pyHeappopVal (pyHeapify ints) == 0
#guard pyHeappopRest (pyHeapify ints) == [1, 2, 3, 6, 5, 4, 7, 9, 8]

#guard pyHeapreplaceVal (pyHeapify ints) 100 == 0
#guard pyHeapreplaceRest (pyHeapify ints) 100 == [1, 2, 3, 6, 5, 4, 7, 9, 100, 8]

#guard pyHeappushpopVal (pyHeapify ints) (-1) == -1
#guard pyHeappushpopRest (pyHeapify ints) (-1) == [0, 1, 3, 2, 5, 4, 7, 9, 6, 8]
#guard pyHeappushpopVal (pyHeapify ints) 100 == 0
#guard pyHeappushpopRest (pyHeapify ints) 100 == [1, 2, 3, 6, 5, 4, 7, 9, 100, 8]
#guard pyHeappushpopVal ([] : List Int) 7 == 7
#guard pyHeappushpopRest ([] : List Int) 7 == []

/-- Pop `n` times: draining a heap gives its elements in ascending order. -/
private def drainAll {α : Type} [Ord α] [Inhabited α] : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => pyHeappopVal (x :: xs) :: drainAll n (pyHeappopRest (x :: xs))

#guard drainAll 10 (pyHeapify ints) == [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

private def strs : List String := ["pear", "apple", "fig", "date", "cherry"]

#guard pyHeapify strs == ["apple", "cherry", "fig", "date", "pear"]
#guard pyHeappopVal (pyHeapify strs) == "apple"
#guard pyHeappopRest (pyHeapify strs) == ["cherry", "date", "fig", "pear"]
#guard pyHeappush (pyHeapify strs) "banana" ==
  ["apple", "cherry", "banana", "date", "pear", "fig"]

#guard pyHeapify [(5 : ℚ)/2, 3/2, 13/4, 1/2] == [1/2, 3/2, 13/4, 5/2]

#guard pyHeapify ([2.5, -0.75, 10.0, -0.75, 0.5] : List Float) == [-0.75, -0.75, 10.0, 2.5, 0.5]

-- Tuple heaps compare lexicographically, as Python tuples do.
private def pairs : List (Int × Int) := [(5, 1), (2, 9), (10, 0), (2, 3)]

#guard pyHeapify pairs == [(2, 3), (2, 9), (10, 0), (5, 1)]
#guard pyHeappopVal (pyHeapify pairs) == (2, 3)

/-- Ordered by `prio` alone, like a class whose `__lt__` compares one field: two jobs with the same
priority compare as equal although they are different values. -/
structure HeapqTestJob where
  prio : Int
  name : String
  deriving BEq, Inhabited

instance : Ord HeapqTestJob := ⟨fun a b => compare a.prio b.prio⟩

private def jobs : List HeapqTestJob :=
  [⟨2, "a"⟩, ⟨1, "b"⟩, ⟨1, "c"⟩, ⟨2, "d"⟩, ⟨1, "e"⟩]

-- CPython's own layout and pop order for these elements; breaking ties by position instead would
-- give `b e c d a`.
#guard (pyHeapify jobs).map (·.name) == ["c", "e", "a", "d", "b"]
#guard (drainAll 5 (pyHeapify jobs)).map (·.name) == ["c", "e", "b", "d", "a"]
#guard (jobs.foldl pyHeappush []).map (·.name) == ["b", "e", "c", "d", "a"]
#guard (drainAll 5 (jobs.foldl pyHeappush [])).map (·.name) == ["b", "c", "e", "d", "a"]

private def same : List HeapqTestJob := [⟨0, "p"⟩, ⟨0, "q"⟩, ⟨0, "r"⟩, ⟨0, "s"⟩]

#guard (same.foldl pyHeappush []).map (·.name) == ["p", "q", "r", "s"]
#guard (drainAll 4 (same.foldl pyHeappush [])).map (·.name) == ["p", "r", "q", "s"]

-- Six equal elements: slots 0 to 5 need three bits, so `Converted` runs three times.
private def six : List HeapqTestJob :=
  [⟨0, "p"⟩, ⟨0, "q"⟩, ⟨0, "r"⟩, ⟨0, "s"⟩, ⟨0, "t"⟩, ⟨0, "u"⟩]

#guard (six.foldl pyHeappush []).map (·.name) == ["p", "q", "r", "s", "t", "u"]
#guard (pyHeapify six).map (·.name) == ["u", "t", "r", "s", "q", "p"]
#guard (drainAll 6 (pyHeapify six)).map (·.name) == ["u", "r", "p", "q", "t", "s"]

-- An item equal to the root: `heappushpop` returns it, `heapreplace` returns the root.
private def tied : HeapqTestJob := ⟨1, "x"⟩

#guard (pyHeappushpopVal (pyHeapify jobs) tied).name == "x"
#guard (pyHeappushpopRest (pyHeapify jobs) tied).map (·.name) == ["c", "e", "a", "d", "b"]
#guard (pyHeapreplaceVal (pyHeapify jobs) tied).name == "c"
#guard (pyHeapreplaceRest (pyHeapify jobs) tied).map (·.name) == ["e", "b", "a", "d", "x"]

-- `nsmallest` / `nlargest` are `sorted(...)[:n]`: equal elements keep their order.
-- CPython's own code agrees: every tie below is between `==` values (equal ints or int keys).
private def nums : List Int := [5, -2, 9, 0, -2, 7, 3]

#guard pyNsmallest 3 nums == [-2, -2, 0]
#guard pyNlargest 3 nums == [9, 7, 5]
#guard pyNsmallest 0 nums == []
#guard pyNlargest (-1) nums == []
#guard pyNsmallest 10 nums == [-2, -2, 0, 3, 5, 7, 9]
#guard pyNsmallestKey 3 nums (fun (v : Int) => v.natAbs) == [0, -2, -2]
#guard pyNlargestKey 3 nums (fun (v : Int) => v.natAbs) == [9, 7, 5]
#guard (pyNsmallestKey 2 jobs (fun (j : HeapqTestJob) => j.prio)).map (·.name) == ["b", "c"]
#guard (pyNlargestKey 2 jobs (fun (j : HeapqTestJob) => j.prio)).map (·.name) == ["a", "d"]

/-- Rows with no ordering of their own: `key=` makes `nsmallest`/`nlargest` compare only the keys. -/
structure HeapqTestRow where
  name : String
  score : Int

private def rows : List HeapqTestRow := [⟨"a", 3⟩, ⟨"b", 7⟩, ⟨"c", 5⟩, ⟨"d", 7⟩]

#guard (pyNlargestKey 2 rows (fun (r : HeapqTestRow) => r.score)).map (·.name) == ["b", "d"]
#guard (pyNsmallestKey 2 rows (fun (r : HeapqTestRow) => r.score)).map (·.name) == ["a", "c"]

/-! The converted module itself, and the property of `PyAny` that `HeapqDef.lean` relies on. -/

private def boxed : List PyAny :=
  [.int 9, .int 8, .int 7, .int 6, .int 5, .int 4, .int 3, .int 2, .int 1, .int 0]

#guard Converted.heapify boxed ==
  [.int 0, .int 1, .int 3, .int 2, .int 5, .int 4, .int 7, .int 9, .int 6, .int 8]
#guard (Converted.heappop (Converted.heapify boxed)).1 == PyAny.int 0

-- Equal elements are boxed as `.int r` and `.float r`; the two must compare as equal.
#guard PyAny.cmp (.int 3) (.float 3) == some Ordering.eq
#guard PyAny.cmp (.float 2) (.int 3) == some Ordering.lt
