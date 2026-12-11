import PastaLean.PyAPI

open PastaLean

/-! ## `remove` / `update` / `clear` dispatch on the receiver, not the method name

`list`, `set` and `dict` share these three method names, and codegen emits one Lean name for each.
Every arm below is a shape that previously reached the wrong container's runtime function and failed
to elaborate. Each protocol is checked on its concrete receivers AND on a boxed (`PyAny`) one, since
the boxed instances are hand-written twins with nothing else holding them in step.
-/

#guard pyRemove ([1, 2, 3, 2] : List Int) (2 : Int) == [1, 3, 2]
#guard pyRemove ["a", "b", "a"] "a" == ["b", "a"]
#guard (pyRemove (pySetFromList ([1, 2, 3] : List Int)) (2 : Int)).toList == [1, 3]

#guard (pyUpdate (pySetFromList ([1, 2] : List Int)) (pySetFromList ([2, 3] : List Int))).toList == [1, 2, 3]
#guard (pyUpdate (Std.HashMap.ofList [("a", 1)]) (Std.HashMap.ofList [("a", 9), ("b", 2)])).toList.length == 2
#guard (pyUpdate (Std.HashMap.ofList [("a", 1)]) (Std.HashMap.ofList [("a", 9)]))["a"]! == 9

#guard pyClear ([1, 2, 3] : List Int) == ([] : List Int)
#guard (pyClear (pySetFromList ([1, 2] : List Int))).toList == ([] : List Int)
#guard (pyClear (Std.HashMap.ofList [("a", 1)])).isEmpty

/-! The boxed twins. A concrete needle keeps its own type at the call site, so these also exercise
the generic `PyToValue` instances that box it. -/

private def boxedList : PyAny := .list [.int 1, .int 2, .int 3, .int 2]
private def boxedStr : PyAny := .str "hello"

#guard pyRemove boxedList (2 : Int) == PyAny.list [.int 1, .int 3, .int 2]
#guard pyClear boxedList == PyAny.list []
#guard pyUpdate (PyAny.dict [(.str "a", .int 1)]) (PyAny.dict [(.str "b", .int 2)])
         == PyAny.dict [(.str "a", .int 1), (.str "b", .int 2)]
#guard pyCount boxedList (2 : Int) == 2
#guard pyIndex boxedList (3 : Int) == 2
#guard pyFind boxedStr "ll" == 2
#guard pyFind boxedStr "z" == -1

/-! `find` carries Python's optional `start`, which `str.find` already honoured before it was routed
through the protocol. -/
#guard pyFind "abcabc" "b" == 1
#guard pyFind "abcabc" "b" 2 == 4
#guard pyFind ([1, 2, 1] : List Int) (1 : Int) 1 == 2
#guard pyFind boxedStr "l" 3 == 3
