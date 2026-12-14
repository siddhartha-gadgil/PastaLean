import PastaLean.PyAPI.Dicts
import PastaLean.PyAPI.CommonProtocols.Length
import PastaLean.PyAPI.CommonProtocols.Mapping
import PastaLean.PyAPI.CommonProtocols.Pop
import PastaLean.PyAPI.Sets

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
