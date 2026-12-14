import PastaLean.PyAPI.PyAny
import PastaLean.PyAPI.Arrays
import PastaLean.PyAPI.PyDict

open PastaLean

/-! The raising forms of the partial operations. Input that Python rejects is an `Except.error`
carrying the exception Python raises; input that Python accepts gives what the total form gives. -/

private def okOf {α : Type} (r : Except PyException α) : Option α :=
  match r with
  | .ok v => some v
  | .error _ => none

private def kindOf {α : Type} (r : Except PyException α) : Option String :=
  match r with
  | .ok _ => none
  | .error e => some e.kind

private def msgOf {α : Type} (r : Except PyException α) : Option String :=
  match r with
  | .ok _ => none
  | .error e => some e.msg

/-! ### `xs[i]`, `s[i]`, `d[k]` -/

#guard okOf (pyGetItemE ([10, 20, 30] : List Int) (1 : Int) : Except PyException Int) == some 20
#guard okOf (pyGetItemE ([10, 20, 30] : List Int) (-1 : Int) : Except PyException Int) == some 30
#guard okOf (pyGetItemE ([10, 20, 30] : List Int) (-3 : Int) : Except PyException Int) == some 10
#guard kindOf (pyGetItemE ([10, 20, 30] : List Int) (3 : Int) : Except PyException Int) == some "IndexError"
#guard kindOf (pyGetItemE ([10, 20, 30] : List Int) (-4 : Int) : Except PyException Int) == some "IndexError"
#guard kindOf (pyGetItemE ([] : List Int) (0 : Int) : Except PyException Int) == some "IndexError"
#guard msgOf (pyGetItemE ([10] : List Int) (5 : Int) : Except PyException Int) == some "list index out of range"

#guard okOf (pyGetItemE (#[10, 20, 30] : Array Int) (1 : Int) : Except PyException Int) == some 20
#guard okOf (pyGetItemE (#[10, 20, 30] : Array Int) (-1 : Int) : Except PyException Int) == some 30
#guard kindOf (pyGetItemE (#[10, 20, 30] : Array Int) (3 : Int) : Except PyException Int) == some "IndexError"
#guard kindOf (pyGetItemE (#[10, 20, 30] : Array Int) (-4 : Int) : Except PyException Int) == some "IndexError"
#guard msgOf (pyGetItemE (#[] : Array Int) (0 : Int) : Except PyException Int) == some "list index out of range"

#guard okOf (pyGetItemE "abc" (-1 : Int) : Except PyException String) == some "c"
#guard okOf (pyGetItemE "abc" (0 : Int) : Except PyException String) == some "a"
#guard kindOf (pyGetItemE "abc" (3 : Int) : Except PyException String) == some "IndexError"
#guard kindOf (pyGetItemE "" (0 : Int) : Except PyException String) == some "IndexError"

private def scores : Std.HashMap String Int := Std.HashMap.ofList [("a", 1), ("b", 2)]
private def squares : Std.HashMap Int String := Std.HashMap.ofList [(3, "nine")]

#guard okOf (pyGetItemE scores "b" : Except PyException Int) == some 2
#guard kindOf (pyGetItemE scores "zz" : Except PyException Int) == some "KeyError"
-- Python's `str(KeyError(k))` is the key's `repr`
#guard msgOf (pyGetItemE scores "zz" : Except PyException Int) == some "'zz'"
#guard okOf (pyGetItemE squares (3 : Int) : Except PyException String) == some "nine"
#guard msgOf (pyGetItemE squares (4 : Int) : Except PyException String) == some "4"

-- A typed dict is a `PyDict`, and reads a missing key the same way.
private def scoresDict : PyDict String Int := PyDict.ofList [("a", 1), ("b", 2)]

#guard okOf (pyGetItemE scoresDict "b" : Except PyException Int) == some 2
#guard kindOf (pyGetItemE scoresDict "zz" : Except PyException Int) == some "KeyError"
#guard msgOf (pyGetItemE scoresDict "zz" : Except PyException Int) == some "'zz'"

-- boxed values
private def boxedDict : PyAny := PyAny.dict [(PyAny.str "a", PyAny.int 1)]
private def boxedList : PyAny := PyAny.list [PyAny.int 1, PyAny.int 2]

#guard okOf (pyGetItemE boxedDict (PyAny.str "a") : Except PyException PyAny) == some (PyAny.int 1)
#guard kindOf (pyGetItemE boxedDict (PyAny.str "b") : Except PyException PyAny) == some "KeyError"
#guard msgOf (pyGetItemE boxedDict (PyAny.str "b") : Except PyException PyAny) == some "'b'"
#guard okOf (pyGetItemE boxedList (PyAny.int (-1)) : Except PyException PyAny) == some (PyAny.int 2)
#guard kindOf (pyGetItemE boxedList (PyAny.int 2) : Except PyException PyAny) == some "IndexError"
#guard kindOf (pyGetItemE boxedList (PyAny.str "k") : Except PyException PyAny) == some "TypeError"
#guard kindOf (pyGetItemE PyAny.none (PyAny.str "k") : Except PyException PyAny) == some "TypeError"
#guard msgOf (pyGetItemE PyAny.none (PyAny.str "k") : Except PyException PyAny) ==
  some "'NoneType' object is not subscriptable"
-- A `bool` index is the int 0 or 1, as in Python (`["a", "b"][True]` is `"b"`).
#guard okOf (pyGetItemE boxedList (PyAny.bool true) : Except PyException PyAny) == some (PyAny.int 2)
#guard okOf (pyGetItemE boxedList (PyAny.bool false) : Except PyException PyAny) == some (PyAny.int 1)
#guard kindOf (pyGetItemE (PyAny.list [PyAny.int 1]) (PyAny.bool true) : Except PyException PyAny) ==
  some "IndexError"
#guard okOf (pyGetItemE (PyAny.str "xy") (PyAny.bool true) : Except PyException PyAny) ==
  some (PyAny.str "y")
-- A boxed tuple reads its elements as `(1, 2)[i]` does, with the tuple's messages.
private def boxedTuple : PyAny := PyAny.tuple [PyAny.int 1, PyAny.int 2]

#guard okOf (pyGetItemE boxedTuple (PyAny.int 0) : Except PyException PyAny) == some (PyAny.int 1)
#guard okOf (pyGetItemE boxedTuple (PyAny.int (-1)) : Except PyException PyAny) == some (PyAny.int 2)
#guard okOf (pyGetItemE boxedTuple (PyAny.bool true) : Except PyException PyAny) == some (PyAny.int 2)
#guard kindOf (pyGetItemE boxedTuple (PyAny.int 2) : Except PyException PyAny) == some "IndexError"
#guard msgOf (pyGetItemE boxedTuple (PyAny.int 2) : Except PyException PyAny) ==
  some "tuple index out of range"
#guard msgOf (pyGetItemE boxedTuple (PyAny.str "k") : Except PyException PyAny) ==
  some "tuple indices must be integers or slices, not str"

/-! ### `next(iter(xs))` -/

#guard okOf (pyFirstE ([4, 5] : List Int) : Except PyException Int) == some 4
#guard okOf (pyFirstE "xy" : Except PyException String) == some "x"
#guard kindOf (pyFirstE ([] : List Int) : Except PyException Int) == some "StopIteration"

/-! ### `int(text)` and `float(text)` -/

#guard okOf (pyIntE "42" : Except PyException Int) == some 42
#guard okOf (pyIntE " -7 " : Except PyException Int) == some (-7)
#guard okOf (pyIntE "1_000" : Except PyException Int) == some 1000
#guard okOf (pyIntE (7 : Int) : Except PyException Int) == some 7
#guard okOf (pyIntE true : Except PyException Int) == some 1
#guard kindOf (pyIntE "abc" : Except PyException Int) == some "ValueError"
#guard kindOf (pyIntE "" : Except PyException Int) == some "ValueError"
#guard kindOf (pyIntE "1.5" : Except PyException Int) == some "ValueError"
#guard msgOf (pyIntE "abc" : Except PyException Int) ==
  some "invalid literal for int() with base 10: 'abc'"
#guard msgOf (pyIntE "it's" : Except PyException Int) ==
  some "invalid literal for int() with base 10: \"it's\""

#guard okOf (pyFloatE "1.5" : Except PyException Float) == some 1.5
#guard okOf (pyFloatE " 2 " : Except PyException Float) == some 2.0
#guard okOf (pyFloatE "1e3" : Except PyException Float) == some 1000.0
#guard okOf (pyFloatE "3." : Except PyException Float) == some 3.0
#guard okOf (pyFloatE "1_000.5" : Except PyException Float) == some 1000.5
#guard okOf (pyFloatE "inf" : Except PyException Float) == some (1.0 / 0.0)
#guard okOf (pyFloatE (7 : Int) : Except PyException Float) == some 7.0
#guard kindOf (pyFloatE "abc" : Except PyException Float) == some "ValueError"
#guard kindOf (pyFloatE "" : Except PyException Float) == some "ValueError"
#guard kindOf (pyFloatE "12x" : Except PyException Float) == some "ValueError"
#guard kindOf (pyFloatE "1__0" : Except PyException Float) == some "ValueError"
#guard msgOf (pyFloatE "abc" : Except PyException Float) ==
  some "could not convert string to float: 'abc'"

#guard okOf (pyRatE "1.5" : Except PyException Rat) == some (3 / 2)
#guard okOf (pyRatE " 2 " : Except PyException Rat) == some 2
#guard okOf (pyRatE "1e3" : Except PyException Rat) == some 1000
#guard okOf (pyRatE "3." : Except PyException Rat) == some 3
#guard okOf (pyRatE "1_000.5" : Except PyException Rat) == some (2001 / 2)
#guard okOf (pyRatE "-0.25" : Except PyException Rat) == some (-1 / 4)
#guard kindOf (pyRatE "abc" : Except PyException Rat) == some "ValueError"
#guard kindOf (pyRatE "" : Except PyException Rat) == some "ValueError"
#guard kindOf (pyRatE "12x" : Except PyException Rat) == some "ValueError"

-- The exact (rational) parser accepts a text exactly when the float parser does: `pyParseRat?` is
-- built on `pyParseFloat?`, and this pins that coupling against a rational parser of its own.
#guard ["1.5", " 2 ", "1e3", "abc", "", "inf", "-0.25", "3.", "1_000.5", "12x", "1__0", ".5", "5.",
    "1e", "e3", "--1"].all fun t => (pyParseFloat? t).isSome == (pyParseRat? t).isSome

-- The total forms keep their values (a `pyPanic` default on bad text).
#guard pyFloat "oops" == (0.0 : Float)
#guard pyRat "1.5" == (3 / 2 : Rat)
#guard pyRat "oops" == (0 : Rat)
#guard pyInt "oops" == 0

/-! ### `int(x)` of a boxed value -/

#guard okOf (pyIntE (PyAny.str "12") : Except PyException Int) == some 12
#guard okOf (pyIntE (PyAny.str " 7 ") : Except PyException Int) == some 7
#guard okOf (pyIntE (PyAny.str "1_0") : Except PyException Int) == some 10
#guard okOf (pyIntE (PyAny.str "+5") : Except PyException Int) == some 5
#guard okOf (pyIntE (PyAny.int 7) : Except PyException Int) == some 7
#guard okOf (pyIntE (PyAny.bool true) : Except PyException Int) == some 1
#guard okOf (pyIntE (PyAny.float (37 / 10)) : Except PyException Int) == some 3
#guard okOf (pyIntE (PyAny.float (-37 / 10)) : Except PyException Int) == some (-3)
#guard kindOf (pyIntE (PyAny.str "x") : Except PyException Int) == some "ValueError"
#guard kindOf (pyIntE (PyAny.str "") : Except PyException Int) == some "ValueError"
#guard kindOf (pyIntE (PyAny.str "1.5") : Except PyException Int) == some "ValueError"
#guard msgOf (pyIntE (PyAny.str "x") : Except PyException Int) ==
  some "invalid literal for int() with base 10: 'x'"
#guard kindOf (pyIntE (PyAny.list [PyAny.int 1]) : Except PyException Int) == some "TypeError"
#guard kindOf (pyIntE (PyAny.dict [(PyAny.str "a", PyAny.int 1)]) : Except PyException Int) ==
  some "TypeError"
#guard kindOf (pyIntE PyAny.none : Except PyException Int) == some "TypeError"
#guard msgOf (pyIntE PyAny.none : Except PyException Int) ==
  some "int() argument must be a string, a bytes-like object or a real number, not 'NoneType'"
#guard msgOf (pyIntE (PyAny.list []) : Except PyException Int) ==
  some "int() argument must be a string, a bytes-like object or a real number, not 'list'"

-- The total `int(x)` of a boxed string reads the text as `int()` of a `str` does; `None`, a list or
-- a dict is a `pyPanic` default.
#guard ["12", " 7 ", "1_0", "+5", "-3", "x", "", "1.5"].all fun t => pyInt (PyAny.str t) == pyInt t
#guard pyInt PyAny.none == 0
#guard pyInt (PyAny.list [PyAny.int 1]) == 0

/-! ### `//`, `%` and `/` by zero -/

#guard okOf (pyFloorDivE (7 : Int) (2 : Int) : Except PyException Int) == some 3
#guard okOf (pyFloorDivE (-7 : Int) (2 : Int) : Except PyException Int) == some (-4)
#guard okOf (pyFloorDivE (7 : Int) (-2 : Int) : Except PyException Int) == some (-4)
#guard kindOf (pyFloorDivE (1 : Int) (0 : Int) : Except PyException Int) == some "ZeroDivisionError"
#guard msgOf (pyFloorDivE (1 : Int) (0 : Int) : Except PyException Int) ==
  some "integer division or modulo by zero"
#guard okOf (pyModE (-7 : Int) (2 : Int) : Except PyException Int) == some 1
#guard okOf (pyModE (7 : Int) (-2 : Int) : Except PyException Int) == some (-1)
#guard kindOf (pyModE (1 : Int) (0 : Int) : Except PyException Int) == some "ZeroDivisionError"
#guard msgOf (pyModE (1 : Int) (0 : Int) : Except PyException Int) == some "integer modulo by zero"

#guard okOf (pyFloorDivE (7 : Nat) (2 : Nat) : Except PyException Nat) == some 3
#guard kindOf (pyFloorDivE (7 : Nat) (0 : Nat) : Except PyException Nat) == some "ZeroDivisionError"
#guard okOf (pyFloorDivE (7 : Rat) (2 : Rat) : Except PyException Rat) == some 3
#guard kindOf (pyFloorDivE (3 : Rat) (0 : Rat) : Except PyException Rat) == some "ZeroDivisionError"
#guard kindOf (pyModE (3.5 : Float) (0.0 : Float) : Except PyException Float) == some "ZeroDivisionError"
#guard kindOf (pyFloorDivE (3.5 : Float) (-0.0 : Float) : Except PyException Float) ==
  some "ZeroDivisionError"

#guard okOf (pyDivE (7 : Int) (2 : Int) : Except PyException Rat) == some (7 / 2)
#guard kindOf (pyDivE (1 : Int) (0 : Int) : Except PyException Rat) == some "ZeroDivisionError"
#guard msgOf (pyDivE (1 : Int) (0 : Int) : Except PyException Rat) == some "division by zero"
#guard okOf (pyTrueDivE (7 : Int) (2 : Int) : Except PyException Float) == some 3.5
#guard kindOf (pyTrueDivE (1 : Int) (0 : Int) : Except PyException Float) == some "ZeroDivisionError"

-- A float operand makes the message name the float operation, as CPython's does.
#guard msgOf (pyFloorDivE (7.0 : Float) (0.0 : Float) : Except PyException Float) ==
  some "float floor division by zero"
#guard msgOf (pyFloorDivE (7 : Int) (0.0 : Float) : Except PyException Float) ==
  some "float floor division by zero"
#guard msgOf (pyModE (7.5 : Float) (0 : Int) : Except PyException Float) == some "float modulo by zero"
#guard msgOf (pyModE (3 : Rat) (0 : Rat) : Except PyException Rat) == some "float modulo by zero"
#guard msgOf (pyTrueDivE (1.0 : Float) (0.0 : Float) : Except PyException Float) ==
  some "float division by zero"
#guard msgOf (pyTrueDivE (1 : Int) (0.0 : Float) : Except PyException Float) ==
  some "float division by zero"
#guard msgOf (pyTrueDivE (1 : Int) (0 : Int) : Except PyException Float) == some "division by zero"
#guard msgOf (pyDivE (3 : Rat) (0 : Int) : Except PyException Rat) == some "float division by zero"
#guard msgOf (pyModE (PyAny.float (15 / 2)) (PyAny.int 0) : Except PyException PyAny) ==
  some "float modulo by zero"
#guard msgOf (pyFloorDivE (PyAny.int 7) (PyAny.bool false) : Except PyException PyAny) ==
  some "integer division or modulo by zero"
