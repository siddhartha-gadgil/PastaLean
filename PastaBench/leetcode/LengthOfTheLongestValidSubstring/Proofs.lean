import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Libraries.datetime
open Std.Do

set_option linter.all false

set_option maxHeartbeats 800000


/-! HUMAN-WRITTEN. `pastabench.py regen` never touches this file.
    The `def`s and theorem statements below restate `Generated.lean`. -/

/- Python source converted to produce the Lean below (the exact input to PastaLean):

from pastalean.contracts import *
import random
import functools
import collections
import string
import math
import datetime
from typing import *
from functools import *
from collections import *
from itertools import *
from heapq import *
from bisect import *
from string import *
from operator import *
from math import *

def longestValidSubstring(word: str, forbidden: List[str]) -> int:
    Ensures(0 <= Result() <= len(word))

    s = set(forbidden)
    ans = i = 0
    for j in range(len(word)):
        Invariant(0 <= j <= len(word))
        Invariant(0 <= i <= j)
        Invariant(0 <= ans <= j)
        Invariant(ans <= len(word))

        for k in range(j, max(j - 10, i - 1), -1):
            # Loop bounds imply max(j - 10, i - 1) < k <= j.
            # With outer invariants 0 <= i and j < len(word),
            # this implies 0 <= k < len(word), making the slice safe.
            Invariant(0 <= j < len(word))
            Invariant(0 <= i <= j)
            Invariant(0 <= k < len(word))
            Invariant(k <= j)
            if word[k:j + 1] in s:
                i = k + 1
                break
        ans = max(ans, j - i + 1)
        Assert(0 <= ans <= j + 1)
    return ans
-/

namespace PastaBench.leetcode.LengthOfTheLongestValidSubstring

def longestValidSubstring := fun (word : String) ↦ fun (forbidden : List String) ↦
  (do
    let mut s : PastaLean.PySet String := PastaLean.pySet forbidden
    let mut ans : Int := (0 : Int)
    let mut i : Int := (0 : Int)
    for j in (PastaLean.pyRange (PastaLean.pyLen word)) do
      let _ := Libraries.passta.pyPassInvariant (decide ((0 : Int) ≤ j) && decide (j ≤ PastaLean.pyLen word))
      let _ := Libraries.passta.pyPassInvariant (decide ((0 : Int) ≤ i) && decide (i ≤ j))
      let _ := Libraries.passta.pyPassInvariant (decide ((0 : Int) ≤ ans) && decide (ans ≤ j))
      let _ := Libraries.passta.pyPassInvariant (decide (ans ≤ PastaLean.pyLen word))
      for k in (PastaLean.pyRange (PastaLean.pyMax [j -ₚ (10 : Int), i -ₚ (1 : Int)]) j (-(1 : Int))) do
        -- Loop bounds imply max(j - 10, i - 1) < k <= j.
        -- With outer invariants 0 <= i and j < len(word),
        -- this implies 0 <= k < len(word), making the slice safe.
        let _ := Libraries.passta.pyPassInvariant (decide ((0 : Int) ≤ j) && decide (j < PastaLean.pyLen word))
        let _ := Libraries.passta.pyPassInvariant (decide ((0 : Int) ≤ i) && decide (i ≤ j))
        let _ := Libraries.passta.pyPassInvariant (decide ((0 : Int) ≤ k) && decide (k < PastaLean.pyLen word))
        let _ := Libraries.passta.pyPassInvariant (decide (k ≤ j))
        if h_1 : PastaLean.pyContains s (PastaLean.pySlice word (some k) (some (j +ₚ (1 : Int))) none) then 
          i := k +ₚ (1 : Int)
          break
      ans := PastaLean.pyMax [ans, j -ₚ i +ₚ (1 : Int)]
      let _ := Libraries.passta.pyPassAssert (decide ((0 : Int) ≤ ans) && decide (ans ≤ j +ₚ (1 : Int)))
    return ans : Id _)

theorem pyRange_neg1_lb {stop start x : Int} (h : x ∈ PastaLean.pyRange stop start (-1)) :
    stop < x ∧ x ≤ start := by
  simp only [PastaLean.pyRange] at h
  norm_num [List.mem_map, List.mem_range'] at h
  omega

theorem pyRange_neg1_lb_eq {stop start x : Int} {pre suf : List Int}
    (h : PastaLean.pyRange stop start (-1) = pre ++ x :: suf) : stop < x ∧ x ≤ start := by
  apply pyRange_neg1_lb
  rw [h]; simp [List.mem_append, List.mem_cons]

@[spec]
theorem longestValidSubstring_spec :
    ⦃⌜True⌝⦄ longestValidSubstring word forbidden ⦃⇓ans => ⌜(0 : Int) ≤ ans ∧ ans ≤ PastaLean.pyLen word⌝⦄ :=
  by
  try
    mvcgen [longestValidSubstring, PastaLean.pyRange_forIn, PastaLean.pyRange_forIn_start] invariants
    · ⇓⟨cur, ans, i⟩ =>
      ⌜(0 : Int) ≤ ans ∧ ans ≤ PastaLean.pyLen word ∧ (0 : Int) ≤ i⌝
    · ⇓⟨cur, i⟩ =>
      ⌜(0 : Int) ≤ i⌝
  all_goals first
    | (simp (config:={zetaDelta:=true}) only [taste_ingr] at * <;> omega)
    | (simp_all (config:={zetaDelta:=true}) [taste_ingr, pyTruthy, PyTruthy.truthy, PyHSub.hSub, PyHAdd.hAdd, PyHMul.hMul] <;> (first | omega | (have hlb := (pyRange_neg1_lb_eq (by assumption)).1; omega) | grind | (split_ifs <;> omega) | grind +locals | (simp only [List.range_eq_range'] at * <;> grind [List.length_of_range'_eq_append_cons, List.eq_of_range'_eq_append_cons])))

theorem longestValidSubstring_correct :
    ∀ (word : String),
      ∀ (forbidden : List String),
        let ans := (longestValidSubstring word forbidden).run;
        (0 : Int) ≤ ans ∧ ans ≤ PastaLean.pyLen word :=
  by
  intro word forbidden
  exact longestValidSubstring_spec True.intro

def longestValidSubstring'rn := fun (word : String) ↦ fun (forbidden : List String) ↦
  Id.run
    (do
      let mut s : PastaLean.PySet String := PastaLean.pySet forbidden
      let mut ans : Int := (0 : Int)
      let mut i : Int := (0 : Int)
      for j in (PastaLean.pyRange (PastaLean.pyLen word)) do
        let _ := Libraries.passta.pyPassInvariant (decide ((0 : Int) ≤ j) && decide (j ≤ PastaLean.pyLen word))
        let _ := Libraries.passta.pyPassInvariant (decide ((0 : Int) ≤ i) && decide (i ≤ j))
        let _ := Libraries.passta.pyPassInvariant (decide ((0 : Int) ≤ ans) && decide (ans ≤ j))
        let _ := Libraries.passta.pyPassInvariant (decide (ans ≤ PastaLean.pyLen word))
        for k in (PastaLean.pyRange (PastaLean.pyMax [j -ₚ (10 : Int), i -ₚ (1 : Int)]) j (-(1 : Int))) do
          -- Loop bounds imply max(j - 10, i - 1) < k <= j.
          -- With outer invariants 0 <= i and j < len(word),
          -- this implies 0 <= k < len(word), making the slice safe.
          let _ := Libraries.passta.pyPassInvariant (decide ((0 : Int) ≤ j) && decide (j < PastaLean.pyLen word))
          let _ := Libraries.passta.pyPassInvariant (decide ((0 : Int) ≤ i) && decide (i ≤ j))
          let _ := Libraries.passta.pyPassInvariant (decide ((0 : Int) ≤ k) && decide (k < PastaLean.pyLen word))
          let _ := Libraries.passta.pyPassInvariant (decide (k ≤ j))
          if h_1 : PastaLean.pyContains s (PastaLean.pySlice word (some k) (some (j +ₚ (1 : Int))) none) then 
            i := k +ₚ (1 : Int)
            break
        ans := PastaLean.pyMax [ans, j -ₚ i +ₚ (1 : Int)]
        let _ := Libraries.passta.pyPassAssert (decide ((0 : Int) ≤ ans) && decide (ans ≤ j +ₚ (1 : Int)))
      return ans)

end PastaBench.leetcode.LengthOfTheLongestValidSubstring
