import PastaLean.PyAPI.PyAny

/-! Runtime checks for the `PyAny` boxing fallback. -/

open PastaLean

-- A multi-return function boxes to `PyAny` by coercing each branch — no explicit wrapper.
private def classify (x : Int) : PyAny := if x > 0 then "positive" else (0 : Int)

/-- info: "positive" -/
#guard_msgs in #eval pyStringify (classify 5)
/-- info: "0" -/
#guard_msgs in #eval pyStringify (classify (-3))

-- Each scalar type boxes and prints with Python's `str()` form.
#guard pyStringify (toValue (42 : Int)) == "42"
#guard pyStringify (toValue true) == "True"
#guard pyStringify (toValue "hi") == "hi"
#guard pyStringify (PyAny.none) == "None"
-- A list prints with quoted string elements (Python `repr` inside a container).
#guard pyStringify (PyAny.list [.int 1, .str "a"]) == "[1, 'a']"

-- Truthiness matches Python: 0 / "" / None / [] are falsy.
#guard pyTruthy (PyAny.int 0) == false
#guard pyTruthy (PyAny.int 3) == true
#guard pyTruthy (PyAny.str "") == false
#guard pyTruthy (PyAny.none) == false
#guard pyTruthy (PyAny.list []) == false
#guard pyTruthy (PyAny.list [.int 1]) == true

def add (a b : PyAny) : PyAny := a +ₚ b

/-- info: PastaLean.PyAny.int 8 -/
#guard_msgs in
#eval add 3 5

/-- info: PastaLean.PyAny.str "hiworld" -/
#guard_msgs in
#eval add "hi" "world"

/-- info: PastaLean.PyAny.none -/
#guard_msgs in
#eval add 3 "neg" -- type mismatch: int + str is not defined

/-
If this seems odd, the below snippet is from Python Repl:
```python
>>> True + True
2
```
-/
/-- info: PastaLean.PyAny.int 2 -/
#guard_msgs in
#eval add true true


-- Boxing round-trips by equality.
#guard (toValue (5 : Int)) == PyAny.int 5

-- `PyAny`'s order is PARTIAL: `1 <= "a"` is false, which is Python raising `TypeError`. The
-- generic `Ord`-derived fallbacks must not win here even where a converted library opens them,
-- because `Ord PyAny` collapses incomparable tags to `.eq` — taking that route would make
-- `1 <= "a"` true and silently discharge every comparability side condition a heap proof carries.
section
open scoped PastaLean.Generic
#guard decide ((1 : PyAny) ≤ ("a" : PyAny)) == false
#guard decide ((1 : PyAny) < ("a" : PyAny)) == false
#guard decide ((1 : PyAny) ≤ (2 : PyAny)) == true
end

-- A boxed dict display keeps insertion order; a repeated key keeps its first position and takes its last value.
private def pairStrings (d : PyAny) : List (String × String) :=
  (PyAny.pairsOf d).map fun (k, v) => (pyStringify k, pyStringify v)

#guard pairStrings (PyAny.dictOfPairs [(.str "a", .int 1), (.str "b", .int 2), (.str "a", .int 3)]) == [("a", "3"), ("b", "2")]
#guard pairStrings (PyAny.dictOfPairs (PyAny.pairsOf (PyAny.dictOfPairs [(.str "k", .int 1), (.str "m", .int 5)]) ++ [(.str "k", .int 2)])) == [("k", "2"), ("m", "5")]
#guard PyAny.dictOfPairs [] == PyAny.dict []
#guard PyAny.pairsOf (.int 1) == []

-- A boxed value reads back as its concrete type by its runtime tag.
#guard (pyUnbox (PyAny.int 3) : Int) == 3
#guard (pyUnbox (PyAny.bool true) : Int) == 1
#guard (pyUnbox (PyAny.str "a") : String) == "a"
#guard (pyUnbox (PyAny.list [.str "a"]) : List String) == ["a"]
#guard (pyUnbox (PyAny.dict [(.str "k", .int 1)]) : Std.HashMap String Int).size == 1
#guard (pyUnbox PyAny.none : Option String) == none
#guard (pyUnbox (PyAny.str "x") : Option String) == some "x"
