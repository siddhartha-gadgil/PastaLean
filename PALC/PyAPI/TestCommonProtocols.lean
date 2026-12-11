import PastaLean.PyAPI.CommonProtocols.Length
import PastaLean.PyAPI.CommonProtocols.Membership
import PastaLean.PyAPI.CommonProtocols.Iterable
import PastaLean.PyAPI.CommonProtocols.Clear
import PastaLean.PyAPI.CommonProtocols.Pop
import PastaLean.PyAPI.CommonProtocols.Sorting
import PastaLean.PyAPI.CommonProtocols.Reversed
import PastaLean.PyAPI.CommonProtocols.Mapping
import PastaLean.PyAPI.CommonProtocols.GetItem
import PastaLean.PyAPI.CommonProtocols.SetItem
import PastaLean.PyAPI.CommonProtocols.Truthy

open PastaLean

/-! ## Fundamental-instance resolution smoke test

These `example`s pin the MOST COMMON container operations at their exact types (`List Int` indexed
by `Int` yielding `Int`, etc.). They exist to fail the PALC build LOUDLY if any future runtime change
makes a core instance ambiguous or missing — e.g. adding a second `PySetItem (List Int) _ _` instance
makes the `β` outParam ambiguous and silently breaks `a[i] = v` across ~all of LeetCode. Keep them
explicitly typed (no literal defaulting) so a resolution regression is caught here, not in an eval. -/
section CoreInstanceResolution
example (xs : List Int) (i v : Int) : List Int := pySetItem xs i v
example (xs : List Int) (i : Int)   : Int      := pyGetItem xs i
example (xs : List Int)             : Int      := pyLen xs
example (xs : List Int) (v : Int)   : Bool     := pyContains xs v
example (xs : List Int)             : Bool     := pyTruthy xs
example (s : String) (i : Int)      : String   := pyGetItem s i
example (s : String)                : Int      := pyLen s
example (m : Std.HashMap Int Int) (k v : Int) : Std.HashMap Int Int := pySetItem m k v
example (m : Std.HashMap Int Int) (k : Int)   : Int := pyGetItem m k
end CoreInstanceResolution

private def sortStrings (xs : List String) : List String :=
  xs.mergeSort (fun a b => compare a b != Ordering.gt)

/-- info: 4 -/
#guard_msgs in
#eval pyLen [1, 2, 3, 4]

/-- info: 5 -/
#guard_msgs in
#eval pyLen "hello"

/-- info: 2 -/
#guard_msgs in
#eval pyLen (Std.HashMap.ofList [("a", 1), ("b", 2)] : Std.HashMap String Int)

/-- info: true -/
#guard_msgs in
#eval pyContains ([1, 2, 3] : List Nat) (2 : Nat)

/-- info: false -/
#guard_msgs in
#eval pyContains ([1, 2, 3] : List Nat) (9 : Nat)

/-- info: true -/
#guard_msgs in
#eval pyContains "analytics" "a"

/-- info: false -/
#guard_msgs in
#eval pyContains "analytics" "z"

/-- info: true -/
#guard_msgs in
#eval pyContains (Std.HashMap.ofList [("x", 1), ("y", 2)] : Std.HashMap String Int) "x"

/-- info: [1, 2, 3] -/
#guard_msgs in
#eval pyIter [1, 2, 3]

/-- info: "abc" -/
#guard_msgs in
#eval String.join <| pyIter "abc"

/-- info: [] -/
#guard_msgs in
#eval pyClear [1, 2, 3]

/-- info: 0 -/
#guard_msgs in
#eval pyLen (pyClear (Std.HashMap.ofList [("k", 1)] : Std.HashMap String Int))

/-- info: (some 2, [1, 3]) -/
#guard_msgs in
#eval pyPop ([1, 2, 3] : List Int) (1 : Int)

/-- info: (some 50, [4, 5]) -/
#guard_msgs in
#eval pyPop ([4, 5] : List Int) (99 : Int) (some (50 : Int))

/-- info: (some 7, ["a"]) -/
#guard_msgs in
#eval
  let popped := pyPop (Std.HashMap.ofList [("a", 1), ("b", 7)] : Std.HashMap String Int) "b"
  (popped.1, sortStrings <| pyKeys popped.2)

/-- info: [1, 1, 3, 4, 5] -/
#guard_msgs in
#eval pySort [3, 1, 4, 1, 5]

/-- info: "abc" -/
#guard_msgs in
#eval String.join <| pySort "cba"

/-- info: ["a", "m", "z"] -/
#guard_msgs in
#eval pySort (Std.HashMap.ofList [("z", 1), ("a", 2), ("m", 3)] : Std.HashMap String Int)

/-- info: [2, 9] -/
#guard_msgs in
#eval pySort ((9, 2) : Int × Int)

/-- info: [3, 2, 1] -/
#guard_msgs in
#eval pyIter (pyReversed ([1, 2, 3] : List Int))

/-- info: "cba" -/
#guard_msgs in
#eval String.join <| pyIter (pyReversed "abc")

/-- info: 13 -/
#guard_msgs in
#eval do
  let x := pyLen ([1, 2, 3] : List Nat)
  pure (x + 10)

/-- info: "count=3" -/
#guard_msgs in
#eval do
  let x := pyLen (Std.HashMap.ofList [("red", 1), ("green", 2), ("blue", 3)] : Std.HashMap String Int)
  pure s!"count={x}"

/-- info: [1, 2, 4, 7] -/
#guard_msgs in
#eval do
  let x := pySort ([7, 1, 4, 2] : List Int)
  pure x

/-- info: "abcd" -/
#guard_msgs in
#eval do
  let x := pySort "dbca"
  pure (String.join x)

/-- info: ("size=3", [1, 3, 5]) -/
#guard_msgs in
#eval do
  let sorted := pySort ([5, 1, 3] : List Int)
  let size := pyLen sorted
  pure (s!"size={size}", sorted)

/-! ## Tuples -/

#guard pyContains (("LOW", "MEDIUM") : String × String) "MEDIUM"
#guard !(pyContains (("LOW", "MEDIUM") : String × String) "MED")
#guard !(pyContains (("LOW", "MEDIUM") : String × String) "")
#guard pyContains (("a", "bc", "def") : String × String × String) "bc"
#guard !(pyContains (("a", "bc", "def") : String × String × String) "de")
#guard pyContains ((1, 2) : Int × Int) (2 : Int)
#guard !(pyContains ((1, 2) : Int × Int) (3 : Int))

#guard pyIter (("ab", "cd") : String × String) == ["ab", "cd"]
#guard pyIter (("a", "bc", "def") : String × String × String) == ["a", "bc", "def"]
#guard pyIter ((1, 2, 3) : Int × Int × Int) == ([1, 2, 3] : List Int)
#guard pyGetItem (("ab", "cd") : String × String) (-1 : Int) == "cd"
#guard pyIter (pyReversed (("a", "bc") : String × String)) == ["bc", "a"]

-- No coercion turns a tuple into a list, so comparing one with a list does not elaborate (Python's
-- `(1, 2) == [1, 2]` is False). A tuple given for a `Tuple[T, ...]` parameter is converted at the call.
#guard_msgs (drop info) in
#check_failure (((1 : Int), (2 : Int)) == [(1 : Int), (2 : Int)])
#guard_msgs (drop info) in
#check_failure ([(1 : Int), (2 : Int)] == ((1 : Int), (2 : Int)))
#guard_msgs (drop info) in
#check_failure (((1 : Int), (2 : Int)) != [(1 : Int), (2 : Int)])
#guard_msgs (drop info) in
#check_failure (decide (((1 : Int), (2 : Int)) < [(1 : Int), (2 : Int)]))
-- The conversion keeps each member of a tuple of pairs whole.
#guard pyIter ((("ab", "c"), ("de", "f")) : (String × String) × (String × String)) == [("ab", "c"), ("de", "f")]

-- A one-element unpack target `(a,) = xs` binds the single item.
#guard pyUnpack1 (["only"] : List String) == "only"
#guard pyUnpack1 ([7] : List Int) == (7 : Int)

-- Python: (2, 0) >= (1, 7) is True, since the first members already differ.
#guard decide ((((2 : Int), (0 : Int)) : Int × Int) ≥ ((1 : Int), (7 : Int)))
#guard decide ((((1 : Int), (7 : Int)) : Int × Int) ≤ ((2 : Int), (0 : Int)))
#guard decide ((("apple", "zebra") : String × String) ≤ ("banana", "mango"))
#guard decide ((((1 : Int), ((5 : Int), (0 : Int))) : Int × Int × Int) ≤ ((2 : Int), ((0 : Int), (0 : Int))))
#guard !decide ((((0 : Int), (9 : Int)) : Int × Int) ≥ ((1 : Int), (7 : Int)))
#guard decide ((((1 : Int), (6 : Int)) : Int × Int) ≤ ((1 : Int), (7 : Int)))
#guard decide ((((1 : Int), (6 : Int)) : Int × Int) < ((1 : Int), (7 : Int)))
#guard !decide ((((1 : Int), (7 : Int)) : Int × Int) < ((1 : Int), (7 : Int)))
#guard decide ((((2 : Int), (0 : Int)) : Int × Int) > ((1 : Int), (7 : Int)))
#guard !decide ((((1 : Int), (7 : Int)) : Int × Int) > ((1 : Int), (7 : Int)))
#guard decide ((("apple", "zebra") : String × String) < ("banana", "mango"))
#guard decide ((((1 : Int), ((7 : Int), (0 : Int))) : Int × Int × Int) < ((1 : Int), ((7 : Int), (1 : Int))))
#guard decide ((((1 : Int), "a") : Int × String) < ((1 : Int), "b"))
