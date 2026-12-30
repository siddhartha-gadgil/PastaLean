import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

def factorial := fun (n : Int) ↦
  Id.run
    (do
      let mut acc : Int := (1 : Int)
      let mut i : Int := (2 : Int)
      while (i ≤ n) do
        acc := acc *ₚ i
        i := i +ₚ (1 : Int)
      return acc)

attribute [simp, taste_ingr] factorial

def factorial'rn := fun (n : Int) ↦
  Id.run
    (do
      let mut acc : Int := (1 : Int)
      let mut i : Int := (2 : Int)
      while (i ≤ n) do
        acc := acc *ₚ i
        i := i +ₚ (1 : Int)
      return acc)

def gcd := fun (a : Int) ↦ fun (b : Int) ↦
  Id.run
    (do
      let mut a := a
      let mut b := b
      while (b ≠ (0 : Int)) do
        let mut t : Int := b
        b := a %ₚ b
        a := t
      return a)

attribute [simp, taste_ingr] gcd

def gcd'rn := fun (a : Int) ↦ fun (b : Int) ↦
  Id.run
    (do
      let mut a := a
      let mut b := b
      while (b != (0 : Int)) do
        let mut t : Int := b
        b := a %ₚ b
        a := t
      return a)

def count_vowels := fun (s : String) ↦
  Id.run
    (do
      let mut total : Int := (0 : Int)
      for ch in (PastaLean.pyIter s) do
        if h_1 : PastaLean.pyContains "aeiouAEIOU" ch then 
          total := total +ₚ (1 : Int)
      return total)

attribute [simp, taste_ingr] count_vowels

def count_vowels'rn := fun (s : String) ↦
  Id.run
    (do
      let mut total : Int := (0 : Int)
      for ch in (PastaLean.pyIter s) do
        if h_1 : PastaLean.pyContains "aeiouAEIOU" ch then 
          total := total +ₚ (1 : Int)
      return total)

def list_max : List Int → PastaLean.ProofMode.PyProofM Int := fun (xs : List Int) ↦ do
  if h_1 : PastaLean.pyLen xs = (0 : Int) then 
    throw (PastaLean.PyException.Raise "ValueError" (ToString.toString "empty"))
  let mut best : Int := xs⦋(0 : Int)⦌
  for x in (PastaLean.pyIter xs) do
    if h_2 : x > best then 
      best := x
  return best

attribute [simp] list_max

def list_max'rn : List Int → PastaLean.PyExcept Int := fun (xs : List Int) ↦ do
  if h_1 : PastaLean.pyLen xs == (0 : Int) then 
    throw (PastaLean.PyException.Raise "ValueError" (ToString.toString "empty"))
  let mut best : Int := xs⦋(0 : Int)⦌
  for x in (PastaLean.pyIter xs) do
    if h_2 : x > best then 
      best := x
  return best

def running_total := fun (xs : List Int) ↦
  Id.run
    (do
      let mut out : List Int := []
      let mut acc : Int := (0 : Int)
      for x in (PastaLean.pyIter xs) do
        acc := acc +ₚ x
        out := PastaLean.pyAppend out acc
      return out)

attribute [simp, taste_ingr] running_total

def running_total'rn := fun (xs : List Int) ↦
  Id.run
    (do
      let mut out : List Int := []
      let mut acc : Int := (0 : Int)
      for x in (PastaLean.pyIter xs) do
        acc := acc +ₚ x
        out := PastaLean.pyAppend out acc
      return out)

def tally := fun (d : Std.HashMap Int Int) ↦
  Id.run
    (do
      let mut total : Int := (0 : Int)
      for k in (PastaLean.pyIter d) do
        total := total +ₚ d⦋k⦌
      return total)

attribute [simp, taste_ingr] tally

def tally'rn := fun (d : Std.HashMap Int Int) ↦
  Id.run
    (do
      let mut total : Int := (0 : Int)
      for k in (PastaLean.pyIter d) do
        total := total +ₚ d⦋k⦌
      return total)

def drain := fun (xs : List Int) ↦
  Id.run
    (do
      let mut xs := xs
      let mut total : Int := (0 : Int)
      while (PastaLean.pyLen xs > (0 : Int)) do
        total := total +ₚ xs⦋PastaLean.pyLen xs -ₚ (1 : Int)⦌
        xs := PastaLean.pyPopRest xs
      let p'_ret_1 := (total, xs)
      return p'_ret_1)

attribute [simp, taste_ingr] drain

def drain'rn := fun (xs : List Int) ↦
  Id.run
    (do
      let mut xs := xs
      let mut total : Int := (0 : Int)
      while (PastaLean.pyLen xs > (0 : Int)) do
        total := total +ₚ xs⦋PastaLean.pyLen xs -ₚ (1 : Int)⦌
        xs := PastaLean.pyPopRest xs
      let p'_ret_1 := (total, xs)
      return p'_ret_1)

def head_of := fun (xs : List Int) ↦ xs⦋(0 : Int)⦌

attribute [simp, taste_ingr] head_of

def head_of'rn := fun (xs : List Int) ↦ xs⦋(0 : Int)⦌

end PastaLean.User.Root

