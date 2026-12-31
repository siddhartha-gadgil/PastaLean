import showcases.pair_count.Generated

/-!
Count pairs of positions with x + y ≤ limit. Compare PastaLean's translation
of the nested loops in pairs.py with a sorted two-pointer sweep in Lean.

From the project root after building PastaLean and installing its Python CLI:

    d=showcases/pair_count
    pastalean translate "$d/pairs.py" --no-check -o /tmp/pairs.lean
    cmp /tmp/pairs.lean "$d/Generated.lean"
    lake env lean -o "$d/Generated.olean" "$d/Generated.lean"
    LEAN_PATH=. lake env lean "$d/Proof.lean"

The #@ comments document the intended properties. The proofs below establish
them directly for the translated model. OpenAI Codex wrote this example.
-/

open PastaLean.User.Root

namespace PairProof

def row (k : Int) (ys : List Int) (x : Int) :=
  (ys.filter fun y => decide (x+y ≤ k)).length

def count (k : Int) (xs ys : List Int) := (xs.map (row k ys)).sum

-- Discard an entire column, or accept an entire row. Keep duplicate entries.
def sweep (k : Int) (xs ys : List Int) (left acc : Nat) : Nat :=
  match xs, ys with
  | [], _ | _, [] => acc
  | x :: xt, y :: yt =>
    if x+y ≤ k then sweep k xt (y::yt) left (acc+left)
    else sweep k (x::xt) yt (left-1) acc
termination_by xs.length + ys.length

def up (a b : Int) := decide (a ≤ b)
def down (a b : Int) := decide (b ≤ a)

def fast (xs ys : List Int) (k : Int) : Int :=
  sweep k (xs.mergeSort up) (ys.mergeSort down) ys.length 0

theorem sweep_ok (k : Int) (xs ys : List Int) (acc : Nat)
    (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≥ ·)) :
    sweep k xs ys ys.length acc = acc + count k xs ys := by
  induction xs generalizing ys acc with
  | nil => simp [sweep, count]
  | cons x xt ih =>
    obtain ⟨hxt, hx'⟩ := List.pairwise_cons.mp hx
    induction ys generalizing acc with
    | nil =>
      have zero (l : List Int) : (l.map (row k [])).sum = 0 := by
        induction l with
        | nil => rfl
        | cons z zs h => simp [h, row]
      simp [sweep, count, zero, row]
    | cons y yt jh =>
      obtain ⟨hyt, hy'⟩ := List.pairwise_cons.mp hy
      rw [sweep]
      split
      · have all : row k (y::yt) x = (y::yt).length := by
          unfold row
          apply congrArg List.length
          apply List.filter_eq_self.mpr
          intro z hz
          simp only [List.mem_cons] at hz
          have : z ≤ y := hz.elim (by intro e; omega) (hyt z)
          simp only [decide_eq_true_eq]
          omega
        rw [ih _ _ hx' hy]
        simp [count, all, Nat.add_assoc]
      · have drop : count k (x::xt) (y::yt) = count k (x::xt) yt := by
          unfold count
          apply congrArg List.sum
          apply List.map_congr_left
          intro z hz
          simp only [List.mem_cons] at hz
          have : x ≤ z := hz.elim (by intro e; omega) (hxt z)
          simp [row, show ¬z+y ≤ k by omega]
        rw [drop]
        exact jh _ hy'

theorem correct (xs ys : List Int) (k : Int) : fast xs ys k = ↑(count k xs ys) := by
  have hx : (xs.mergeSort up).Pairwise (· ≤ ·) := by
    simpa [up] using List.pairwise_mergeSort (le := up)
      (by simp [up]; omega) (by simp [up]; omega) xs
  have hy : (ys.mergeSort down).Pairwise (· ≥ ·) := by
    simpa [down, ge_iff_le] using List.pairwise_mergeSort (le := down)
      (by simp [down]; omega) (by simp [down]; omega) ys
  have py := List.mergeSort_perm ys down
  have same : row k (ys.mergeSort down) = row k ys := by
    funext z
    exact (py.filter (fun y => decide (z+y ≤ k))).length_eq
  change (↑(sweep k (xs.mergeSort up) (ys.mergeSort down) ys.length 0) : Int) = ↑(count k xs ys)
  rw [← py.length_eq, sweep_ok k _ _ _ hx hy, Nat.zero_add]
  unfold count
  rw [same, ((List.mergeSort_perm xs up).map _).sum_nat]

-- The exact increment for any starting accumulator strengthens each invariant.
def inner (k x : Int) (ys : List Int) (a : Int) : Int := Id.run do
  let mut c := a
  for y in ys do
    if k ≥ y + x then c := c + 1
  return c

theorem inner_ok (k x : Int) (ys : List Int) (a : Int) :
    inner k x ys a = a + row k ys x := by
  induction ys generalizing a with
  | nil => simp [inner, row]
  | cons y ys ih =>
    unfold inner at *
    simp only [List.forIn_cons]
    by_cases h : k ≥ y + x
    · rw [ite_eq_left h]
      have e : x + y ≤ k := by omega
      simpa [row, e, Int.add_assoc, Int.add_comm, Int.add_left_comm] using ih (a+1)
    · rw [ite_eq_right h]
      have e : ¬ x + y ≤ k := by omega
      simpa [row, e] using ih a

def outer (k : Int) (xs ys : List Int) (a : Int) : Int := Id.run do
  let mut c := a
  for x in xs do
    c := inner k x ys c
  return c

theorem outer_ok (k : Int) (xs ys : List Int) (a : Int) :
    outer k xs ys a = a + count k xs ys := by
  induction xs generalizing a with
  | nil => simp [outer, count]
  | cons x xs ih =>
    unfold outer at *
    simpa [count, inner_ok, Int.add_assoc] using ih (inner k x ys a)

theorem sorted_ok (xs ys : List Int) (limit : Int) :
    fast xs ys limit = count_pairs xs ys limit := by
  change fast xs ys limit = outer limit xs ys 0
  rw [correct, outer_ok, Int.zero_add]

theorem nonneg (xs ys : List Int) (limit : Int) :
    count_pairs xs ys limit ≥ 0 := by
  rw [← sorted_ok, correct]
  omega

-- Both copies of 2 pair with -1 exactly at the cutoff.
example : count_pairs [2, 2] [-1, 0] 1 = 2 := by rfl

end PairProof

/-
MIT License

Copyright (c) 2026 Scott Leibrand

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
Adapted from isc/rules/pairs in integer-search-compiler (8b8b06b).
-/
