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

def numSpecialEquivGroups(words: List[str]) -> int:
    Requires(len(words) == 0 or all(len(w) == len(words[0]) for w in words))

    Ensures(Result() >= 0)
    Ensures(Result() <= len(words))
    Ensures(len(words) == 0 or Result() >= 1)
    
    s = {''.join(sorted(word[::2]) + sorted(word[1::2])) for word in words}
    return len(s)
-/

namespace PastaBench.leetcode.GroupsOfSpecialEquivalentStrings

def numSpecialEquivGroups := fun (words : List String) ↦
  let s :=
    (PastaLean.pySetFromList
        ((PastaLean.pyIter words).map fun (word : String) =>
          PastaLean.pyStringJoin ""
            (PastaLean.pySort (PastaLean.pySlice word none none (some (2 : Int))) +ₚ
              PastaLean.pySort (PastaLean.pySlice word (some (1 : Int)) none (some (2 : Int))))) :
      PastaLean.PySet String)
  PastaLean.pyLen s

attribute [simp] numSpecialEquivGroups

/-! Bounds on the size of `pySetFromList`: it keeps at most one entry per input element, and at
least one when the input is non-empty. -/

private theorem insert_size_le {α : Type} [BEq α] [Hashable α] (s : PastaLean.PySet α) (x : α) :
    (s.insert x).order.size ≤ s.order.size + 1 := by
  simp only [PastaLean.PySet.insert]; split <;> simp

private theorem size_le_insert {α : Type} [BEq α] [Hashable α] (s : PastaLean.PySet α) (x : α) :
    s.order.size ≤ (s.insert x).order.size := by
  simp only [PastaLean.PySet.insert]; split <;> simp

private theorem foldl_insert_size_le {α : Type} [BEq α] [Hashable α] (xs : List α) :
    ∀ acc : PastaLean.PySet α,
      (xs.foldl (fun acc x => acc.insert x) acc).order.size ≤ acc.order.size + xs.length := by
  induction xs with
  | nil => intro acc; simp
  | cons x rest ih =>
    intro acc
    have h1 := insert_size_le acc x
    have h2 := ih (acc.insert x)
    simp only [List.foldl_cons, List.length_cons]
    omega

private theorem foldl_insert_size_mono {α : Type} [BEq α] [Hashable α] (xs : List α) :
    ∀ acc : PastaLean.PySet α,
      acc.order.size ≤ (xs.foldl (fun acc x => acc.insert x) acc).order.size := by
  induction xs with
  | nil => intro acc; simp
  | cons x rest ih =>
    intro acc
    simp only [List.foldl_cons]
    exact le_trans (size_le_insert acc x) (ih _)

private theorem setFromList_len_le {α : Type} [BEq α] [Hashable α] (xs : List α) :
    (PastaLean.pySetFromList xs).toList.length ≤ xs.length := by
  have h := foldl_insert_size_le xs PastaLean.PySet.empty
  simpa [PastaLean.pySetFromList, PastaLean.PySet.toList, PastaLean.PySet.empty] using h

private theorem setFromList_len_pos {α : Type} [BEq α] [Hashable α] (xs : List α) (h : xs ≠ []) :
    1 ≤ (PastaLean.pySetFromList xs).toList.length := by
  obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil h
  have heq : PastaLean.pySetFromList (x :: rest)
      = rest.foldl (fun acc y => acc.insert y) (PastaLean.PySet.empty.insert x) := rfl
  have hm := foldl_insert_size_mono rest (PastaLean.PySet.empty.insert x)
  have h1 : (PastaLean.PySet.empty.insert x).order.size = 1 := by
    simp [PastaLean.PySet.insert, PastaLean.PySet.empty]
  rw [heq]
  simp only [PastaLean.PySet.toList, Array.length_toList]
  omega

@[taste_ingr]
theorem numSpecialEquivGroups_correct :
    ∀ (words : List String),
      let s :=
        PastaLean.pySetFromList
          ((PastaLean.pyIter words).map fun (word : String) =>
            PastaLean.pyStringJoin ""
              (PastaLean.pySort (PastaLean.pySlice word none none (some (2 : Int))) +ₚ
                PastaLean.pySort (PastaLean.pySlice word (some (1 : Int)) none (some (2 : Int)))))
      (PastaLean.pyLen words = (0 : Int) ∨
          ∀ w ∈ PastaLean.pyIter words, PastaLean.pyLen w = PastaLean.pyLen words⦋(0 : Int)⦌) →
        (numSpecialEquivGroups words ≥ (0 : Int) ∧ numSpecialEquivGroups words ≤ PastaLean.pyLen words) ∧
          (PastaLean.pyLen words = (0 : Int) ∨ numSpecialEquivGroups words ≥ (1 : Int)) :=
  by
  intro words s hyp
  set inner : List String :=
    (PastaLean.pyIter words).map (fun (word : String) =>
      PastaLean.pyStringJoin ""
        (PastaLean.pySort (PastaLean.pySlice word none none (some (2 : Int))) +ₚ
          PastaLean.pySort (PastaLean.pySlice word (some (1 : Int)) none (some (2 : Int))))) with hinner
  have hdef : numSpecialEquivGroups words = ((PastaLean.pySetFromList inner).toList.length : Int) := rfl
  have hpw : PastaLean.pyLen words = (words.length : Int) := rfl
  have hlen : inner.length = words.length := by
    rw [hinner, List.length_map]; rfl
  rw [hdef, hpw]
  have hle := setFromList_len_le inner
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact_mod_cast Nat.zero_le _
  · rw [← hlen]; exact_mod_cast hle
  · rcases Nat.eq_zero_or_pos words.length with hz | hpos
    · left; simp [hz]
    · right
      have hne : inner ≠ [] := List.ne_nil_of_length_pos (by rw [hlen]; exact hpos)
      exact_mod_cast setFromList_len_pos inner hne

def numSpecialEquivGroups'rn := fun (words : List String) ↦
  let s :=
    (PastaLean.pySetFromList
        ((PastaLean.pyIter words).map fun (word : String) =>
          PastaLean.pyStringJoin ""
            (PastaLean.pySort (PastaLean.pySlice word none none (some (2 : Int))) +ₚ
              PastaLean.pySort (PastaLean.pySlice word (some (1 : Int)) none (some (2 : Int))))) :
      PastaLean.PySet String)
  PastaLean.pyLen s

end PastaBench.leetcode.GroupsOfSpecialEquivalentStrings
