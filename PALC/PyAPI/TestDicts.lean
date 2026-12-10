import PastaLean.PyAPI.Dicts
import PastaLean.PyAPI.CommonProtocols.Length
import PastaLean.PyAPI.CommonProtocols.Mapping
import PastaLean.PyAPI.CommonProtocols.Pop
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
#eval itemStrings <| pyUpdate (Std.HashMap.ofList [("left", 1)] : Std.HashMap String Int) [("right", 2), ("up", 3)]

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
