import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 800000

namespace PastaLean.User.Root

-- A CONTRACTED mutator. A function that mutates its parameters hands them back on the return
-- (`annotate_threaded_params`), so its result is the tuple `(value, …mutated)` — and `Result()` names
-- the FIRST component, not the whole tuple. `buildMonadicSpec` used to bind `⇓result => …` against
-- the tuple, which made every generated spec on such a function ill-typed.
-- ONE threaded parameter: the return is the pair `(value, xs)`.
def take_and_clear := fun (xs : List Int) ↦
  (do
    let mut xs := xs
    let mut n : Int := (1 : Int)
    xs := PastaLean.pySetItem xs (0 : Int) (0 : Int)
    let p'_ret_1 := (n, xs)
    return p'_ret_1 : Id _)

@[spec]
theorem take_and_clear_spec :
    ⦃⌜PastaLean.pyLen xs > (0 : Int)⌝⦄ take_and_clear xs ⦃⇓p'_spec_ret =>
      ⌜let result := p'_spec_ret.1;
        result ≥ (0 : Int)⌝⦄ :=
  by
  mvcgen [take_and_clear, PastaLean.pyRange_forIn, PastaLean.pyRange_forIn_start]
  try simp_all (config := { zetaDelta := true }) [taste_ingr]
  all_goals sorry

theorem take_and_clear_correct :
    ∀ (xs : List Int),
      PastaLean.pyLen xs > (0 : Int) →
        let result := (take_and_clear xs).run.1;
        result ≥ (0 : Int) :=
  by
  intro xs hpre
  exact take_and_clear_spec hpre

def take_and_clear'rn := fun (xs : List Int) ↦
  Id.run
    (do
      let mut xs := xs
      let _ := Libraries.passta.pyPassRequires (decide (PastaLean.pyLen xs > (0 : Int)))
      let mut n : Int := (1 : Int)
      xs := PastaLean.pySetItem xs (0 : Int) (0 : Int)
      let p'_ret_1 := (n, xs)
      return p'_ret_1)

-- TWO threaded parameters: the return is `(value, xs, ys)`, which Lean nests to the right as
-- `(value, (xs, ys))` — so the postcondition binder has to destructure one level further than above.
def move_one := fun (xs : List Int) ↦ fun (ys : List Int) ↦
  (do
    let mut xs := xs
    let mut ys := ys
    let mut moved : Int := (0 : Int)
    ys := PastaLean.pyAppend ys xs⦋(0 : Int)⦌
    xs := PastaLean.pySetItem xs (0 : Int) (0 : Int)
    moved := moved +ₚ (1 : Int)
    let p'_ret_1 := (moved, (xs, ys))
    return p'_ret_1 : Id _)

@[spec]
theorem move_one_spec :
    ⦃⌜PastaLean.pyLen xs > (0 : Int)⌝⦄ move_one xs ys ⦃⇓p'_spec_ret =>
      ⌜let result := p'_spec_ret.1;
        result ≥ (0 : Int)⌝⦄ :=
  by
  mvcgen [move_one, PastaLean.pyRange_forIn, PastaLean.pyRange_forIn_start]
  try simp_all (config := { zetaDelta := true }) [taste_ingr]
  all_goals sorry

theorem move_one_correct :
    ∀ (xs : List Int),
      ∀ (ys : List Int),
        PastaLean.pyLen xs > (0 : Int) →
          let result := (move_one xs ys).run.1;
          result ≥ (0 : Int) :=
  by
  intro xs ys hpre
  exact move_one_spec hpre

def move_one'rn := fun (xs : List Int) ↦ fun (ys : List Int) ↦
  Id.run
    (do
      let mut xs := xs
      let mut ys := ys
      let _ := Libraries.passta.pyPassRequires (decide (PastaLean.pyLen xs > (0 : Int)))
      let mut moved : Int := (0 : Int)
      ys := PastaLean.pyAppend ys xs⦋(0 : Int)⦌
      xs := PastaLean.pySetItem xs (0 : Int) (0 : Int)
      moved := moved +ₚ (1 : Int)
      let p'_ret_1 := (moved, (xs, ys))
      return p'_ret_1)

-- A VOID mutator carries no `Result()`: its return is the bare `(xs)`, with no value in front, so the
-- spec must NOT try to project one out.
def clear_first := fun (xs : List Int) ↦
  Id.run
    (do
      let mut xs := xs
      let _ := Libraries.passta.pyPassRequires (decide (PastaLean.pyLen xs > (0 : Int)))
      xs := PastaLean.pySetItem xs (0 : Int) (0 : Int)
      return xs)

attribute [simp, taste_ingr] clear_first

def clear_first'rn := fun (xs : List Int) ↦
  Id.run
    (do
      let mut xs := xs
      let _ := Libraries.passta.pyPassRequires (decide (PastaLean.pyLen xs > (0 : Int)))
      xs := PastaLean.pySetItem xs (0 : Int) (0 : Int)
      return xs)

end PastaLean.User.Root
