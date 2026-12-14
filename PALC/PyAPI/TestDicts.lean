import PastaLean.PyAPI.Dicts
import PastaLean.PyAPI.PyDict
import PastaLean.PyAPI.CommonProtocols.Length
import PastaLean.PyAPI.CommonProtocols.Mapping
import PastaLean.PyAPI.CommonProtocols.Pop
import PastaLean.PyAPI.Sets
import PastaLean.PyAPI.PyAny

open PastaLean

private def sortStrings (xs : List String) : List String :=
  xs.mergeSort (fun a b => compare a b != Ordering.gt)

private def sortInts (xs : List Int) : List Int :=
  xs.mergeSort (fun a b => compare a b != Ordering.gt)

private def itemStrings (m : Std.HashMap String Int) : List String :=
  sortStrings <| (pyItems m).map (fun (k, v) => s!"{k}={v}")

/-- info: ["a=1", "b=2", "c=3"] -/
#guard_msgs in
#eval itemStrings <| Std.HashMap.ofList [("b", 2), ("a", 1), ("c", 3)]

/-- info: ["ant", "bee", "cat"] -/
#guard_msgs in
#eval sortStrings <| pyKeys (Std.HashMap.ofList [("bee", 2), ("cat", 3), ("ant", 1)])

/-- info: [10, 20, 30] -/
#guard_msgs in
#eval sortInts <| pyAnys (Std.HashMap.ofList [("x", 30), ("y", 10), ("z", 20)])

/-- info: 0 -/
#guard_msgs in
#eval pyLen (pyDictClear (Std.HashMap.ofList [("x", 1), ("y", 2)] : Std.HashMap String Int))

/-- info: (some 2, ["a=1"]) -/
#guard_msgs in
#eval
  let popped := pyDictPop (Std.HashMap.ofList [("a", 1), ("b", 2)] : Std.HashMap String Int) "b"
  (popped.1, itemStrings popped.2)

/-- info: (some 99, ["a=1"]) -/
#guard_msgs in
#eval
  let popped := pyDictPop (Std.HashMap.ofList [("a", 1)] : Std.HashMap String Int) "missing" (some 99)
  (popped.1, itemStrings popped.2)

/-- info: ["left=1", "right=2", "up=3"] -/
#guard_msgs in
#eval itemStrings <| pyDictUpdate (Std.HashMap.ofList [("left", 1)] : Std.HashMap String Int) [("right", 2), ("up", 3)]

/-- info: ["left=1", "right=2"] -/
#guard_msgs in
#eval itemStrings <| pyUpdate (Std.HashMap.ofList [("left", 1)] : Std.HashMap String Int)
  (Std.HashMap.ofList [("right", 2)] : Std.HashMap String Int)

/-- info: ["a=1", "b=2"] -/
#guard_msgs in
#eval itemStrings <| pyDict (Std.HashMap.ofList [("b", 2), ("a", 1)] : Std.HashMap String Int)

/-- info: ["a=1", "b=2"] -/
#guard_msgs in
#eval itemStrings <| pyDict ([("b", 2), ("a", 1)] : List (String × Int))

-- A dict whose keys are pairs is copied as a mapping (key type `Int × Int`), not read as a list of pairs.
/-- info: some "x" -/
#guard_msgs in
#eval (pyDict (Std.HashMap.ofList [((1, 2), "x")] : Std.HashMap (Int × Int) String)).get? ((1, 2) : Int × Int)

/-- info: some 10 -/
#guard_msgs in
#eval pyGetOpt? (Std.HashMap.ofList [("apple", 10), ("banana", 20)] : Std.HashMap String Int) "apple"

/-- info: none -/
#guard_msgs in
#eval pyGetOpt? (Std.HashMap.ofList [("apple", 10), ("banana", 20)] : Std.HashMap String Int) "pear"

/-- info: 20 -/
#guard_msgs in
#eval pyGetD (Std.HashMap.ofList [("apple", 10), ("banana", 20)] : Std.HashMap String Int) "banana" 999

/-- info: 999 -/
#guard_msgs in
#eval pyGetD (Std.HashMap.ofList [("apple", 10), ("banana", 20)] : Std.HashMap String Int) "pear" 999

/-- info: 20 -/
#guard_msgs in
#eval pyDictPopValue (Std.HashMap.ofList [("apple", 10), ("banana", 20)] : Std.HashMap String Int) "banana" (-1)

/-- info: -1 -/
#guard_msgs in
#eval pyDictPopValue (Std.HashMap.ofList [("apple", 10), ("banana", 20)] : Std.HashMap String Int) "pear" (-1)

/-- info: none -/
#guard_msgs in
#eval (pyDictPopRest (Std.HashMap.ofList [("apple", 10)] : Std.HashMap String Int) "apple").get? "apple"

/-- info: some 10 -/
#guard_msgs in
#eval (pyDictSetdefaultRest (Std.HashMap.ofList [("apple", 10)] : Std.HashMap String Int) "apple" 99).get? "apple"

/-- info: some 99 -/
#guard_msgs in
#eval (pyDictSetdefaultRest (Std.HashMap.ofList [("apple", 10)] : Std.HashMap String Int) "pear" 99).get? "pear"

-- `d.keys() <= e.keys()` compares the key SETS, not the insertion-ordered key lists.
/-- info: true -/
#guard_msgs in
#eval pySetSubset (pySetFromList (pyKeys (Std.HashMap.ofList [("c", 3), ("b", 9)] : Std.HashMap String Int)))
  (pySetFromList (pyKeys (Std.HashMap.ofList [("a", 1), ("b", 2), ("c", 3)] : Std.HashMap String Int)))

/-- info: false -/
#guard_msgs in
#eval pySetSubset (pySetFromList (pyKeys (Std.HashMap.ofList [("d", 4), ("b", 9)] : Std.HashMap String Int)))
  (pySetFromList (pyKeys (Std.HashMap.ofList [("a", 1), ("b", 2), ("c", 3)] : Std.HashMap String Int)))

/-! `PyDict` keeps insertion order: a key's position is fixed by its first insertion, an update keeps
it, and deleting a key and inserting it again moves it to the end. -/

private def abcDict : PyDict String Int := PyDict.ofList [("a", 1), ("b", 2), ("c", 3)]

-- A repeated key keeps its first position and takes its last value.
#guard pyItems (PyDict.ofList [("b", 2), ("a", 1), ("b", 10)] : PyDict String Int) == [("b", 10), ("a", 1)]
#guard pyItems (pyDictOf ([("y", 1), ("x", 2), ("y", 9)] : List (String × Int)) : PyDict String Int) == [("y", 9), ("x", 2)]

-- Updating a key keeps its position; a new key goes at the end.
#guard pyItems (pySetItem abcDict "b" 9) == [("a", 1), ("b", 9), ("c", 3)]
#guard pyKeys (pySetItem abcDict "z" 0) == ["a", "b", "c", "z"]
#guard pyAnys (pySetItem abcDict "a" 7) == [7, 2, 3]

-- Deleting a key and inserting it again moves it to the end.
#guard pyItems (pySetItem (pyDelItem abcDict "a") "a" 5) == [("b", 2), ("c", 3), ("a", 5)]
#guard pyLen (pyDelItem abcDict "b") == 2

-- Iteration, membership and lookup.
#guard pyIter abcDict == ["a", "b", "c"]
#guard pyContains abcDict "b" && !pyContains abcDict "z"
#guard pyGetItem abcDict "b" == 2
#guard pyGetD abcDict "c" 0 == 3
#guard pyGetD abcDict "z" 0 == 0
#guard pyGetOpt? abcDict "a" == some 1
#guard pyGetOpt? abcDict "z" == (none : Option Int)

-- setdefault, update and pop.
#guard pyItems (pyDictSetdefaultRest abcDict "z" 7) == [("a", 1), ("b", 2), ("c", 3), ("z", 7)]
#guard pyItems (pyDictSetdefaultRest abcDict "a" 7) == [("a", 1), ("b", 2), ("c", 3)]
#guard pyItems (pyUpdate abcDict ([("d", 4), ("a", 9)] : List (String × Int))) ==
  [("a", 9), ("b", 2), ("c", 3), ("d", 4)]
#guard pyKeys (pyDictPopRest abcDict "a") == ["b", "c"]
#guard pyDictPopValue abcDict "b" 0 == 2

-- One-argument `pop` takes a dict key or a list index, as the receiver's type decides.
#guard pyPopOneValue abcDict "b" == 2
#guard pyKeys (pyPopOneRest abcDict "b") == ["a", "c"]
#guard pyPopOneValue ([10, 20, 30] : List Int) (-1 : Int) == 30
#guard pyPopOneRest ([10, 20, 30] : List Int) (0 : Int) == [20, 30]

-- `popitem()` removes the last inserted pair.
#guard pyPopItemValue abcDict == ("c", 3)
#guard pyKeys (pyPopItemRest abcDict) == ["a", "b"]

-- `dict.fromkeys(keys, value)` keeps each key once, in first-seen order.
#guard pyItems (pyDictFromKeys ["x", "y", "x"] (0 : Int) : PyDict String Int) == [("x", 0), ("y", 0)]

-- `a | b` keeps `a`'s positions, takes `b`'s values, and appends `b`'s new keys.
#guard pyItems (pyBitOr abcDict (PyDict.ofList [("b", 20), ("z", 26)] : PyDict String Int)) == [("a", 1), ("b", 20), ("c", 3), ("z", 26)]

-- `sorted(d)` sorts the keys, and `clear()` empties the dict.
#guard pySort (PyDict.ofList [("b", 1), ("a", 2)] : PyDict String Int) == ["a", "b"]
#guard pyLen (pyClear abcDict) == 0

-- Equality ignores order. Printing, and boxing (what `json.dumps` reads), follow insertion order.
#guard (PyDict.ofList [("a", 1), ("b", 2)] : PyDict String Int) == PyDict.ofList [("b", 2), ("a", 1)]
#guard !((PyDict.ofList [("a", 1)] : PyDict String Int) == PyDict.ofList [("a", 2)])
#guard pyPrintStr (PyDict.ofList [("b", 2), ("a", 1)] : PyDict String Int) == "{'b': 2, 'a': 1}"
#guard pyPrintStr (PyDict.empty : PyDict String Int) == "{}"
#guard PyAny.toStr false (toValue (PyDict.ofList [("b", 2), ("a", 1)] : PyDict String Int)) == "{'b': 2, 'a': 1}"

-- Lean's `getElem!`, which codegen emits for a key written as a negated attribute or element, reads the
-- dict as `d[k]` does.
private def signDict : PyDict Int String := PyDict.ofList [(-1, "minus"), (1, "plus")]

#guard getElem! signDict (-1 : Int) == "minus"
#guard getElem? signDict (-1 : Int) == some "minus"
#guard getElem? signDict (2 : Int) == (none : Option String)

-- A stored `None` and an absent key both read as `None` through `get`, as in Python.
#guard pyIsNone (pyGetOpt? (Std.HashMap.ofList [("a", (Option.none : Option String)), ("b", some "x")]) "a")
#guard !pyIsNone (pyGetOpt? (Std.HashMap.ofList [("a", (Option.none : Option String)), ("b", some "x")]) "b")
#guard pyIsNone (pyGetOpt? (Std.HashMap.ofList [("a", (Option.none : Option String)), ("b", some "x")]) "zz")
#guard pyIsNone (pyGetOpt? (Std.HashMap.ofList [("k", PyAny.none), ("m", PyAny.int 3)]) "k")
#guard !pyIsNone (pyGetOpt? (Std.HashMap.ofList [("k", PyAny.none), ("m", PyAny.int 3)]) "m")
#guard pyIsNone (pyGetOpt? (Std.HashMap.ofList [("k", PyAny.none), ("m", PyAny.int 3)]) "zz")
-- The wrapper collapses: an `Option`-valued dict answers `Option T`, a `PyAny`-valued dict answers `PyAny`.
#guard (pyGetOpt? (Std.HashMap.ofList [("a", (Option.none : Option String)), ("b", some "x")]) "b" : Option String) == some "x"
#guard (pyGetOpt? (Std.HashMap.ofList [("k", PyAny.none), ("m", PyAny.int 3)]) "m" : PyAny) == PyAny.int 3
#guard (pyGetOpt? (Std.HashMap.ofList [("k", PyAny.none), ("m", PyAny.int 3)]) "k" : PyAny) == PyAny.none
#guard (pyGetOpt? (Std.HashMap.ofList [("k", PyAny.none), ("m", PyAny.int 3)]) "zz" : PyAny) == PyAny.none
