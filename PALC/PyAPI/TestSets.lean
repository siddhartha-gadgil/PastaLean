import PastaLean.PyAPI.Sets
import PastaLean.PyAPI.CommonProtocols.Length
import PastaLean.PyAPI.CommonProtocols.Pop

open PastaLean

/-! Iterating a set of `Int`s follows the slot order of CPython's hash table. Each `Int` and `Bool`
iteration order below is what CPython's `list(set(xs))` returns for that list; the list of five values
grows the table past its first resize. The operator and `pop` orders follow the model's insert sequence
for the result. Element types without a deterministic hash keep insertion order. -/

#guard pyIter (pySetFromList ([3, 1, 2] : List Int)) == [1, 2, 3]
#guard pyIter (pySetFromList ([10, 2, 7] : List Int)) == [10, 2, 7]
#guard pyIter (pySetFromList ([8, 0, 16, 1] : List Int)) == [8, 0, 16, 1]
#guard pyIter (pySetFromList ([100, 3, 50, 7] : List Int)) == [50, 3, 100, 7]
#guard pyIter (pySetFromList ([9, 17, 1] : List Int)) == [9, 17, 1]
#guard pyIter (pySetFromList ([31, 0, 15, 7, 23] : List Int)) == [0, 7, 15, 23, 31]
#guard pyIter (pySetFromList ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List Int)) == [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
#guard pyIter (pySetFromList ([true, false] : List Bool)) == [false, true]
#guard pyIter (pySetFromList (["b", "a"] : List String)) == ["b", "a"]

-- Printing, sorting, length and equality: printing follows the table, the rest do not depend on order.
#guard pyPrintStr (pySetFromList ([3, 1, 2] : List Int)) == "{1, 2, 3}"
#guard pyPrintStr (pySetFromList ([] : List Int)) == "set()"
#guard pySort (pySetFromList ([3, 1, 2] : List Int)) == [1, 2, 3]
#guard pyLen (pySetFromList ([3, 1, 2] : List Int)) == 3
#guard pySetEq (pySetFromList ([3, 1, 2] : List Int)) (pySetFromList [1, 2, 3])

-- CPython's `hash` of an int: the magnitude modulo 2^61 - 1 with the sign kept, and -1 mapped to -2.
#guard pyIntHash 5 == 5
#guard pyIntHash (-5) == -5
#guard pyIntHash (-1) == -2
#guard pyIntHash 2305843009213693951 == 0
#guard pyIntHash 2305843009213693952 == 1
#guard pyIntHash (-2305843009213693952) == -2

-- The operators build their results in the order CPython inserts the elements.
#guard pyIter (pySetUnion (pySetFromList ([1, 2] : List Int)) (pySetFromList [3, 8])) == [8, 1, 2, 3]
#guard pyIter (pySetDifference (pySetFromList ([8, 0, 16, 1] : List Int)) (pySetFromList [16, 5])) == [8, 0, 1]
#guard pyIter (pySetIntersection (pySetFromList ([3, 1, 2] : List Int)) (pySetFromList [1, 2, 3, 9])) == [1, 2, 3]

-- `pop()` removes the first element in iteration order.
#guard pyPopValue (pySetFromList ([3, 1, 2] : List Int)) == 1
#guard pyIter (pyPopRest (pySetFromList ([3, 1, 2] : List Int))) == [2, 3]
