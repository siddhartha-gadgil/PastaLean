import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

-- @ ensures result >= 0
def count_pairs := fun (xs : List Int) ↦ fun (ys : List Int) ↦ fun (limit : Int) ↦
  Id.run
    (do
      let mut count : Int := (0 : Int)
      for x in (PastaLean.pyIter xs) do
        -- @ invariant count >= 0
        for y in (PastaLean.pyIter ys) do
          -- @ invariant count >= 0
          if h_1 : limit ≥ y +ₚ x then 
            count := count +ₚ (1 : Int)
      return count)

attribute [simp, taste_ingr] count_pairs

def count_pairs'rn := fun (xs : List Int) ↦ fun (ys : List Int) ↦ fun (limit : Int) ↦
  Id.run
    (do
      let mut count : Int := (0 : Int)
      for x in (PastaLean.pyIter xs) do
        -- @ invariant count >= 0
        for y in (PastaLean.pyIter ys) do
          -- @ invariant count >= 0
          if h_1 : limit ≥ y +ₚ x then 
            count := count +ₚ (1 : Int)
      return count)

end PastaLean.User.Root

