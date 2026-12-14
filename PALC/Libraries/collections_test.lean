import Libraries

open Libraries.collections

/-!
`Counter`/`defaultdict` (`PyDefaultDict`) runtime checks. The key one: Python's `Counter.__eq__`
treats a `0`-count (from `cnt[x] -= 1`) as an ABSENT key, so a sliding-window anagram compare
(`Counter(window) == Counter(pattern)`) still matches after a decrement zeroes a key.
-/

-- `Counter({'a':1, 'b':0}) == Counter({'a':1})` — the zero-count key is ignored (both orientations).
#guard ((((PyDefaultDict.empty (0 : Int)).insert "a" 1).insert "b" 0) ==
         ((PyDefaultDict.empty (0 : Int)).insert "a" 1)) == true
#guard (((PyDefaultDict.empty (0 : Int)).insert "a" 1) ==
         (((PyDefaultDict.empty (0 : Int)).insert "a" 1).insert "b" 0)) == true

-- A genuine count difference is NOT equal.
#guard ((((PyDefaultDict.empty (0 : Int)).insert "a" 1).insert "b" 1) ==
         ((PyDefaultDict.empty (0 : Int)).insert "a" 1)) == false

-- `dict(Counter(...))` copies the counts; `d.update(Counter(...))` merges them.
#guard
  let copy : Std.HashMap String Int := PastaLean.pyDict (pyCounter "abca")
  copy.get? "a" == some 2 && copy.get? "c" == some 1 && copy.size == 3
#guard
  let base : Std.HashMap String Int := Std.HashMap.ofList [("z", 9)]
  let merged := PastaLean.pyUpdate base (pyCounter "abca")
  merged.get? "z" == some 9 && merged.get? "b" == some 1 && merged.size == 4

-- A key that is itself a pair is a key, not a `(key, value)` pair: `dict(seen)` keeps `(1, 2) ↦ 1`.
#guard
  let seen := ((PyDefaultDict.empty (0 : Int)).insert ((1, 2) : Int × Int) 1).insert ((3, 4) : Int × Int) 2
  let copy : Std.HashMap (Int × Int) Int := PastaLean.pyDict seen
  copy.get? ((1, 2) : Int × Int) == some 1 && copy.get? ((3, 4) : Int × Int) == some 2 && copy.size == 2

-- `Counter.update` adds counts instead of storing pairs, and `PyDefaultDict` cannot tell a `Counter`
-- from a `defaultdict`, so `update` has no instance for it: this must stay a compile error.
#check_failure PastaLean.pyUpdate (PyDefaultDict.empty (0 : Int) : PyDefaultDict String Int) [("a", 5)]
