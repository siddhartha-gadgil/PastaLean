import PastaLean
import Libraries.heapq.Shim

/-!
The generic shim must agree with the converted CPython `heapq` layout for layout, not just for
the heap property. Every expectation here is the one `converted_test.lean` pins on
`Libraries.heapq.Converted` (produced by CPython 3.12) — at `Int`, `String`, `ℚ` and at a tuple
type, which `PyAny` cannot represent.
-/

open Libraries.heapq

private def ints : List Int := [9, 8, 7, 6, 5, 4, 3, 2, 1, 0]

#guard pyHeapify ints == [0, 1, 3, 2, 5, 4, 7, 9, 6, 8]

#guard ints.foldl pyHeappush [] == [0, 1, 4, 3, 2, 8, 5, 9, 6, 7]

#guard pyHeappopVal (pyHeapify ints) == 0
#guard pyHeappopRest (pyHeapify ints) == [1, 2, 3, 6, 5, 4, 7, 9, 8]

#guard pyHeapreplaceVal (pyHeapify ints) 100 == 0

private def drainI : Nat → List Int → List Int
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs =>
      pyHeappopVal (x :: xs) :: drainI n (pyHeappopRest (x :: xs))

-- Draining a heap sorts it.
#guard drainI 10 (pyHeapify ints) == [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

private def strs : List String := ["pear", "apple", "fig", "date", "cherry"]

#guard pyHeapify strs == ["apple", "cherry", "fig", "date", "pear"]
#guard pyHeappopVal (pyHeapify strs) == "apple"
#guard pyHeappopRest (pyHeapify strs) == ["cherry", "date", "fig", "pear"]
#guard pyHeappush (pyHeapify strs) "banana" ==
  ["apple", "cherry", "banana", "date", "pear", "fig"]

#guard pyHeapify [(5 : ℚ)/2, 3/2, 13/4, 1/2] == [1/2, 3/2, 13/4, 5/2]

-- Tuple heaps are the reason the shim is generic: `(dist, node)` is Python's lexicographic
-- tuple order, which boxing into `PyAny` would turn into a comparison of stringified elements.
private def pairs : List (Int × Int) := [(5, 1), (2, 9), (10, 0), (2, 3)]

#guard pyHeapify pairs == [(2, 3), (2, 9), (10, 0), (5, 1)]
#guard pyHeappopVal (pyHeapify pairs) == (2, 3)
#guard drainI 4 [] == []
