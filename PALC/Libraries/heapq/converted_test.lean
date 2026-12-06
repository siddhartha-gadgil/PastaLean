import Libraries.heapq.TheoremsHeapq

/-!
Runtime checks on the converted CPython `heapq`. Every expected value was produced by running
`heapq` under CPython 3.12, so these pin the exact heap layout, not just the heap property.
The element type is `PyAny`, so the same code runs on ints, strings and floats.
-/

open PastaLean
open Libraries.heapq

private def ints : List PyAny := [.int 9, .int 8, .int 7, .int 6, .int 5,
                                  .int 4, .int 3, .int 2, .int 1, .int 0]


#guard Converted.heapify ints ==
  [.int 0, .int 1, .int 3, .int 2, .int 5, .int 4, .int 7, .int 9, .int 6, .int 8]

#guard ints.foldl Converted.heappush [] ==
  [.int 0, .int 1, .int 4, .int 3, .int 2, .int 8, .int 5, .int 9, .int 6, .int 7]

#guard (Converted.heappop (Converted.heapify ints)).1 == PyAny.int 0
#guard (Converted.heappop (Converted.heapify ints)).2 ==
  [.int 1, .int 2, .int 3, .int 6, .int 5, .int 4, .int 7, .int 9, .int 8]

#guard (Converted.heappushpop (Converted.heapify ints) (.int (-1))).1 == PyAny.int (-1)
#guard (Converted.heappushpop (Converted.heapify ints) (.int 100)).1 == PyAny.int 0
#guard (Converted.heapreplace (Converted.heapify ints) (.int 100)).1 == PyAny.int 0

-- Draining a heap sorts it.
#guard drain 10 (Converted.heapify ints) ==
  [.int 0, .int 1, .int 2, .int 3, .int 4, .int 5, .int 6, .int 7, .int 8, .int 9]

/-! The same converted code on strings. -/

private def strs : List PyAny := [.str "pear", .str "apple", .str "fig", .str "date", .str "cherry"]

#guard Converted.heapify strs ==
  [.str "apple", .str "cherry", .str "fig", .str "date", .str "pear"]

#guard (Converted.heappop (Converted.heapify strs)).1 == PyAny.str "apple"
#guard (Converted.heappop (Converted.heapify strs)).2 ==
  [.str "cherry", .str "date", .str "fig", .str "pear"]

#guard Converted.heappush (Converted.heapify strs) (.str "banana") ==
  [.str "apple", .str "cherry", .str "banana", .str "date", .str "pear", .str "fig"]

#guard drain 5 (Converted.heapify strs) ==
  [.str "apple", .str "cherry", .str "date", .str "fig", .str "pear"]

/-! And on floats. -/

#guard Converted.heapify ([.float (5/2), .float (3/2), .float (13/4), .float (1/2)] : List PyAny) ==
  [.float (1/2), .float (3/2), .float (13/4), .float (5/2)]
