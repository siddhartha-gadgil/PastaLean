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
        let p'post_xs := p'_spec_ret.2;
        result ≥ (0 : Int)⌝⦄ :=
  by
  mvcgen [take_and_clear, PastaLean.pyRange_forIn, PastaLean.pyRange_forIn_start]
  try simp_all (config := { zetaDelta := true }) [taste_ingr]
  all_goals sorry

theorem take_and_clear_correct :
    ∀ (xs : List Int),
      PastaLean.pyLen xs > (0 : Int) →
        let p'_ret := (take_and_clear xs).run;
        let result := p'_ret.1;
        let p'post_xs := p'_ret.2;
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
        let p'post_xs := p'_spec_ret.2.1;
        let p'post_ys := p'_spec_ret.2.2;
        result ≥ (0 : Int)⌝⦄ :=
  by
  mvcgen [move_one, PastaLean.pyRange_forIn, PastaLean.pyRange_forIn_start]
  try simp_all (config := { zetaDelta := true }) [taste_ingr]
  all_goals sorry

theorem move_one_correct :
    ∀ (xs : List Int),
      ∀ (ys : List Int),
        PastaLean.pyLen xs > (0 : Int) →
          let p'_ret := (move_one xs ys).run;
          let result := p'_ret.1;
          let p'post_xs := p'_ret.2.1;
          let p'post_ys := p'_ret.2.2;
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

-- `Requires` reads a parameter's ENTRY value, `Ensures` its EXIT value. Both used to be wrong. A
-- pre-loop `x = e` is inlined into the contract so a snapshot local can be named, but the pass had no
-- guard that `x` was a LOCAL — so a parameter rebinding, including the `xs = bump(xs)` that threading
-- synthesizes from a statement call, was substituted in and the precondition described work the
-- function had not done yet. ONE call triggered it; TWO did not, because the name was then assigned
-- twice. Both shapes are here because that asymmetry is what pins the bug.
def bump := fun (xs : List Int) ↦
  Id.run
    (do
      let mut xs := xs
      xs := PastaLean.pySetItem xs (0 : Int) (xs⦋(0 : Int)⦌ +ₚ (1 : Int))
      return xs)

attribute [simp, taste_ingr] bump

def bump'rn := fun (xs : List Int) ↦
  Id.run
    (do
      let mut xs := xs
      xs := PastaLean.pySetItem xs (0 : Int) (xs⦋(0 : Int)⦌ +ₚ (1 : Int))
      return xs)

def one_call := fun (xs : List Int) ↦
  (do
    let mut xs := xs
    xs := bump xs
    let p'_ret_1 := ((0 : Int), xs)
    return p'_ret_1 : Id _)

@[spec]
theorem one_call_spec :
    ⦃⌜PastaLean.pyLen xs > (0 : Int)⌝⦄ one_call xs ⦃⇓p'_spec_ret =>
      ⌜let result := p'_spec_ret.1;
        let p'post_xs := p'_spec_ret.2;
        PastaLean.pyLen p'post_xs > (0 : Int)⌝⦄ :=
  by
  mvcgen [one_call, PastaLean.pyRange_forIn, PastaLean.pyRange_forIn_start]
  try simp_all (config := { zetaDelta := true }) [taste_ingr]; sorry
  all_goals sorry

theorem one_call_correct :
    ∀ (xs : List Int),
      PastaLean.pyLen xs > (0 : Int) →
        let p'_ret := (one_call xs).run;
        let result := p'_ret.1;
        let p'post_xs := p'_ret.2;
        PastaLean.pyLen p'post_xs > (0 : Int) :=
  by
  intro xs hpre
  exact one_call_spec hpre

def one_call'rn := fun (xs : List Int) ↦
  Id.run
    (do
      let mut xs := xs
      let _ := Libraries.passta.pyPassRequires (decide (PastaLean.pyLen xs > (0 : Int)))
      xs := bump'rn xs
      let p'_ret_1 := ((0 : Int), xs)
      return p'_ret_1)

def two_calls := fun (xs : List Int) ↦
  (do
    let mut xs := xs
    xs := bump xs
    xs := bump xs
    let p'_ret_1 := ((0 : Int), xs)
    return p'_ret_1 : Id _)

@[spec]
theorem two_calls_spec :
    ⦃⌜PastaLean.pyLen xs > (0 : Int)⌝⦄ two_calls xs ⦃⇓p'_spec_ret =>
      ⌜let result := p'_spec_ret.1;
        let p'post_xs := p'_spec_ret.2;
        PastaLean.pyLen p'post_xs > (0 : Int)⌝⦄ :=
  by
  mvcgen [two_calls, PastaLean.pyRange_forIn, PastaLean.pyRange_forIn_start]
  try simp_all (config := { zetaDelta := true }) [taste_ingr]; sorry
  all_goals sorry

theorem two_calls_correct :
    ∀ (xs : List Int),
      PastaLean.pyLen xs > (0 : Int) →
        let p'_ret := (two_calls xs).run;
        let result := p'_ret.1;
        let p'post_xs := p'_ret.2;
        PastaLean.pyLen p'post_xs > (0 : Int) :=
  by
  intro xs hpre
  exact two_calls_spec hpre

def two_calls'rn := fun (xs : List Int) ↦
  Id.run
    (do
      let mut xs := xs
      let _ := Libraries.passta.pyPassRequires (decide (PastaLean.pyLen xs > (0 : Int)))
      xs := bump'rn xs
      xs := bump'rn xs
      let p'_ret_1 := ((0 : Int), xs)
      return p'_ret_1)

-- The exit value of a mutated parameter has to be BOUND, while a snapshot taken above the contract
-- keeps reading the ENTRY value. With the two confused, `sum(xs) == before + 1` collapsed to
-- `sum(xs) == sum(xs) + 1` — false, and it compiled because the proof ends in `sorry`.
def grow := fun (xs : List Int) ↦
  (do
    let mut xs := xs
    let mut before : Int := PastaLean.pySum xs
    xs := PastaLean.pySetItem xs (0 : Int) (xs⦋(0 : Int)⦌ +ₚ (1 : Int))
    let p'_ret_1 := ((0 : Int), xs)
    return p'_ret_1 : Id _)

@[spec]
theorem grow_spec :
    ⦃⌜PastaLean.pyLen xs > (0 : Int)⌝⦄ grow xs ⦃⇓p'_spec_ret =>
      ⌜let result := p'_spec_ret.1;
        let p'post_xs := p'_spec_ret.2;
        PastaLean.pySum p'post_xs = PastaLean.pySum xs +ₚ (1 : Int) ∧ result ≥ (0 : Int)⌝⦄ :=
  by
  mvcgen [grow, PastaLean.pyRange_forIn, PastaLean.pyRange_forIn_start]
  try simp_all (config := { zetaDelta := true }) [taste_ingr]; sorry
  all_goals sorry

theorem grow_correct :
    ∀ (xs : List Int),
      PastaLean.pyLen xs > (0 : Int) →
        let p'_ret := (grow xs).run;
        let result := p'_ret.1;
        let p'post_xs := p'_ret.2;
        PastaLean.pySum p'post_xs = PastaLean.pySum xs +ₚ (1 : Int) ∧ result ≥ (0 : Int) :=
  by
  intro xs hpre
  exact grow_spec hpre

def grow'rn := fun (xs : List Int) ↦
  Id.run
    (do
      let mut xs := xs
      let _ := Libraries.passta.pyPassRequires (decide (PastaLean.pyLen xs > (0 : Int)))
      let mut before : Int := PastaLean.pySum xs
      xs := PastaLean.pySetItem xs (0 : Int) (xs⦋(0 : Int)⦌ +ₚ (1 : Int))
      let p'_ret_1 := ((0 : Int), xs)
      return p'_ret_1)

end PastaLean.User.Root
