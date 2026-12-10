import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 800000

namespace PastaLean.User.Root

-- `Old(p)` is a mutated parameter's value on ENTRY. Without it a postcondition could only read the
-- EXIT value (the bare name), so no claim RELATING the two — "one longer than it was", "the same
-- elements" — could be stated at all, and a mutator's whole contract had to stay hand-written.
-- The two readings of one name, side by side: `xs` is the exit value, `Old(xs)` the entry value.
def push_one := fun (xs : List Int) ↦ fun (v : Int) ↦
  (do
    let mut xs := xs
    xs := PastaLean.pyAppend xs v
    let p'_ret_1 := (PastaLean.pyLen xs, xs)
    return p'_ret_1 : Id _)

@[spec]
theorem push_one_spec :
    ⦃⌜PastaLean.pyLen xs ≥ (0 : Int)⌝⦄ push_one xs v ⦃⇓p'_spec_ret =>
      ⌜let result := p'_spec_ret.1;
        let p'post_xs := p'_spec_ret.2;
        PastaLean.pyLen p'post_xs = PastaLean.pyLen xs +ₚ (1 : Int) ∧
          PastaLean.pySum p'post_xs = PastaLean.pySum xs +ₚ v⌝⦄ :=
  by
  mvcgen [push_one, PastaLean.pyRange_forIn, PastaLean.pyRange_forIn_start]
  try simp_all (config := { zetaDelta := true }) [taste_ingr]; sorry
  all_goals sorry

theorem push_one_correct :
    ∀ (xs : List Int),
      ∀ (v : Int),
        PastaLean.pyLen xs ≥ (0 : Int) →
          let p'_ret := (push_one xs v).run;
          let result := p'_ret.1;
          let p'post_xs := p'_ret.2;
          PastaLean.pyLen p'post_xs = PastaLean.pyLen xs +ₚ (1 : Int) ∧
            PastaLean.pySum p'post_xs = PastaLean.pySum xs +ₚ v :=
  by
  intro xs v hpre
  exact push_one_spec hpre

def push_one'rn := fun (xs : List Int) ↦ fun (v : Int) ↦
  Id.run
    (do
      let mut xs := xs
      let _ := Libraries.passta.pyPassRequires (decide (PastaLean.pyLen xs ≥ (0 : Int)))
      xs := PastaLean.pyAppend xs v
      let p'_ret_1 := (PastaLean.pyLen xs, xs)
      return p'_ret_1)

-- `Old()` beside `Result()`: the returned value against the parameter's entry value.
def take_first := fun (xs : List Int) ↦
  (do
    let mut xs := xs
    let mut first : Int := xs⦋(0 : Int)⦌
    xs := PastaLean.pySetItem xs (0 : Int) (0 : Int)
    let p'_ret_1 := (first, xs)
    return p'_ret_1 : Id _)

@[spec]
theorem take_first_spec :
    ⦃⌜PastaLean.pyLen xs > (0 : Int)⌝⦄ take_first xs ⦃⇓p'_spec_ret =>
      ⌜let result := p'_spec_ret.1;
        let p'post_xs := p'_spec_ret.2;
        result = xs⦋(0 : Int)⦌ ∧ PastaLean.pyLen p'post_xs = PastaLean.pyLen xs⌝⦄ :=
  by
  mvcgen [take_first, PastaLean.pyRange_forIn, PastaLean.pyRange_forIn_start]
  try simp_all (config := { zetaDelta := true }) [taste_ingr]; sorry
  all_goals sorry

theorem take_first_correct :
    ∀ (xs : List Int),
      PastaLean.pyLen xs > (0 : Int) →
        let p'_ret := (take_first xs).run;
        let result := p'_ret.1;
        let p'post_xs := p'_ret.2;
        result = xs⦋(0 : Int)⦌ ∧ PastaLean.pyLen p'post_xs = PastaLean.pyLen xs :=
  by
  intro xs hpre
  exact take_first_spec hpre

def take_first'rn := fun (xs : List Int) ↦
  Id.run
    (do
      let mut xs := xs
      let _ := Libraries.passta.pyPassRequires (decide (PastaLean.pyLen xs > (0 : Int)))
      let mut first : Int := xs⦋(0 : Int)⦌
      xs := PastaLean.pySetItem xs (0 : Int) (0 : Int)
      let p'_ret_1 := (first, xs)
      return p'_ret_1)

-- A VOID mutator: `Old()` is what gives it a postcondition worth proving at all.
def double_all := fun (xs : List Int) ↦
  (do
    let mut xs := xs
    xs := PastaLean.pySetItem xs (0 : Int) (xs⦋(0 : Int)⦌ *ₚ (2 : Int))
    return xs : Id _)

@[spec]
theorem double_all_spec :
    ⦃⌜PastaLean.pyLen xs > (0 : Int)⌝⦄ double_all xs ⦃⇓p'post_xs => ⌜PastaLean.pyLen p'post_xs = PastaLean.pyLen xs⌝⦄ :=
  by
  mvcgen [double_all, PastaLean.pyRange_forIn, PastaLean.pyRange_forIn_start]
  try simp_all (config := { zetaDelta := true }) [taste_ingr]; sorry
  all_goals sorry

theorem double_all_correct :
    ∀ (xs : List Int),
      PastaLean.pyLen xs > (0 : Int) →
        let p'post_xs := (double_all xs).run;
        PastaLean.pyLen p'post_xs = PastaLean.pyLen xs :=
  by
  intro xs hpre
  exact double_all_spec hpre

def double_all'rn := fun (xs : List Int) ↦
  Id.run
    (do
      let mut xs := xs
      let _ := Libraries.passta.pyPassRequires (decide (PastaLean.pyLen xs > (0 : Int)))
      xs := PastaLean.pySetItem xs (0 : Int) (xs⦋(0 : Int)⦌ *ₚ (2 : Int))
      return xs)

-- On a parameter nothing mutates, `Old(n)` and `n` are the same value, and the marker is dropped.
def scale := fun (xs : List Int) ↦ fun (n : Int) ↦ n *ₚ (2 : Int)

attribute [simp] scale

@[taste_ingr]
theorem scale_correct : ∀ (xs : List Int), ∀ (n : Int), n > (0 : Int) → scale xs n = n *ₚ (2 : Int) := by intros; simp_all (config := { zetaDelta := true }) [taste_ingr]

def scale'rn := fun (xs : List Int) ↦ fun (n : Int) ↦ n *ₚ (2 : Int)

end PastaLean.User.Root
