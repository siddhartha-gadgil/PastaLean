import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 800000

namespace PastaLean.User.Root

-- `Implies(a, b)` is material implication from the contracts shim. It had no Lean mapping, so any
-- contract naming it degraded the WHOLE function to a placeholder — a conditional postcondition,
-- the natural shape for a guarded claim, could not be written at all.
def clamp_low := fun (xs : List Int) ↦ fun (lo : Int) ↦
  (do
    let mut m : Int := PastaLean.pyMax xs
    if h_1 : m < lo then 
      return lo
    return m : Id _)

@[spec]
theorem clamp_low_spec :
    ⦃⌜PastaLean.pyLen xs > (0 : Int)⌝⦄ clamp_low xs lo ⦃⇓m =>
      ⌜(m ≥ lo → m = PastaLean.pyMax xs) ∧ (m < lo → m = lo)⌝⦄ :=
  by
  mvcgen [clamp_low, PastaLean.pyRange_forIn, PastaLean.pyRange_forIn_start]
  try simp_all (config := { zetaDelta := true }) [taste_ingr]; sorry; omega
  all_goals sorry

theorem clamp_low_correct :
    ∀ (xs : List Int),
      ∀ (lo : Int),
        PastaLean.pyLen xs > (0 : Int) →
          let m := (clamp_low xs lo).run;
          (m ≥ lo → m = PastaLean.pyMax xs) ∧ (m < lo → m = lo) :=
  by
  intro xs lo hpre
  exact clamp_low_spec hpre

def clamp_low'rn := fun (xs : List Int) ↦ fun (lo : Int) ↦
  Id.run
    (do
      let _ := Libraries.passta.pyPassRequires (decide (PastaLean.pyLen xs > (0 : Int)))
      let mut m : Int := PastaLean.pyMax xs
      if h_1 : m < lo then 
        return lo
      return m)

-- Nested, and over a non-Bool (Python truthiness): `Implies(xs, ...)` reads the list as a condition.
def first_or_zero := fun (xs : List Int) ↦
  (do
    if h_1 : PastaLean.pyLen xs = (0 : Int) then 
      return (0 : Int)
    let p'_ret_1 := xs⦋(0 : Int)⦌
    return p'_ret_1 : Id _)

@[spec]
theorem first_or_zero_spec :
    ⦃⌜True⌝⦄ first_or_zero xs ⦃⇓result =>
      ⌜(PastaLean.pyTruthy xs → PastaLean.pyLen xs > (0 : Int) → result = xs⦋(0 : Int)⦌) ∧
          (¬PastaLean.pyTruthy xs = true → result = (0 : Int))⌝⦄ :=
  by
  mvcgen [first_or_zero, PastaLean.pyRange_forIn, PastaLean.pyRange_forIn_start]
  try simp_all (config := { zetaDelta := true }) [taste_ingr]; simp_all (config := { zetaDelta := true }) [taste_ingr]; intros; simp_all (config := { zetaDelta := true }) [taste_ingr]
  all_goals sorry

theorem first_or_zero_correct :
    ∀ (xs : List Int),
      let result := (first_or_zero xs).run;
      (PastaLean.pyTruthy xs → PastaLean.pyLen xs > (0 : Int) → result = xs⦋(0 : Int)⦌) ∧
        (¬PastaLean.pyTruthy xs = true → result = (0 : Int)) :=
  by
  intro xs
  exact first_or_zero_spec True.intro

def first_or_zero'rn := fun (xs : List Int) ↦ if PastaLean.pyLen xs == (0 : Int) then (0 : Int) else xs⦋(0 : Int)⦌

end PastaLean.User.Root
