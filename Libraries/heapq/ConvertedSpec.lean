/-
GENERATED — do not edit. Regenerate with:

    pastalean library Libraries/heapq --specs-out Libraries/heapq/ConvertedSpec.lean --specs-import Libraries.heapq.proofs.Contracts --specs-binder '[PastaLean.Generic.LawfulPyOrd αₚ]' --proofs Libraries/heapq/proofs/specs

Source: `Libraries/heapq/cpython/heapq_core.contracts.py`
-/

import Libraries.heapq.Converted
import PastaLean.PyVerify.AssertTactic
import Libraries.heapq.proofs.Contracts
import Libraries.passta.PasstaDef
import Std.Tactic.Do

open PastaLean
open Libraries.heapq.Converted
open Std.Do
open scoped PastaLean.Generic

set_option linter.all false

set_option maxHeartbeats 4000000

namespace Libraries.heapq.ConvertedSpec
variable {αₚ : Type} [Ord αₚ] [Inhabited αₚ] [DecidableEq αₚ] [PastaLean.Generic.PyOrd αₚ] [PastaLean.Generic.PyLe αₚ] [PastaLean.Generic.LawfulPyOrd αₚ]


@[spec]
theorem heappush_spec :
    ⦃⌜PastaLean.pyTruthy (comparable (heap +ₚ [item])) = true ∧ PastaLean.pyTruthy (is_heap heap) = true⌝⦄
      heappush (heap : List αₚ) item ⦃⇓p'post_heap =>
      ⌜(PastaLean.pyTruthy (is_heap p'post_heap) = true ∧
            PastaLean.pyTruthy (perm p'post_heap (heap +ₚ [item])) = true) ∧
          PastaLean.pyLen p'post_heap = PastaLean.pyLen heap +ₚ (1 : Int)⌝⦄ :=
  by
  intro hpre
  simp only [pyTruthy, PyTruthy.truthy, pyAddList_eq] at hpre
  obtain ⟨hc, hh⟩ := hpre
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact is_heap_iff.mpr (heappush_isHeap (comparable_iff.mp hc) (is_heap_iff.mp hh))
  · show Converted.perm (Converted.heappush heap item) (heap ++ [item]) = true
    exact perm_of_perm ((heappush_perm heap item).trans
      (List.perm_append_comm (l₁ := [item]) (l₂ := heap)))
  · show ((Converted.heappush heap item).length : Int) = (heap.length : Int) + 1
    rw [heappush_length]
    push_cast
    ring
theorem heappush_correct :
    ∀ (heap : List αₚ),
      ∀ item,
        PastaLean.pyTruthy (comparable (heap +ₚ [item])) = true ∧ PastaLean.pyTruthy (is_heap heap) = true →
          let p'post_heap := (heappush (heap : List αₚ) item).run;
          (PastaLean.pyTruthy (is_heap p'post_heap) = true ∧
              PastaLean.pyTruthy (perm p'post_heap (heap +ₚ [item])) = true) ∧
            PastaLean.pyLen p'post_heap = PastaLean.pyLen heap +ₚ (1 : Int) :=
  by
  intro heap item hpre
  exact heappush_spec hpre

@[spec]
theorem heappop_spec :
    ⦃⌜(PastaLean.pyTruthy (comparable heap) = true ∧ PastaLean.pyTruthy (is_heap heap) = true) ∧
          PastaLean.pyLen heap > (0 : Int)⌝⦄
      heappop (heap : List αₚ) ⦃⇓p'_spec_ret =>
      ⌜let result := p'_spec_ret.1;
        let p'post_heap := p'_spec_ret.2;
        ((PastaLean.pyTruthy (is_heap p'post_heap) = true ∧
              PastaLean.pyTruthy (perm ([result] +ₚ p'post_heap) heap) = true) ∧
            PastaLean.pyLen p'post_heap = PastaLean.pyLen heap -ₚ (1 : Int)) ∧
          ∀ i ∈ PastaLean.pyIter (PastaLean.pyRange (PastaLean.pyLen p'post_heap)), result ≤ p'post_heap⦋i⦌⌝⦄ :=
  by
  intro hpre
  simp only [pyTruthy, PyTruthy.truthy, pyLen_list] at hpre
  obtain ⟨⟨hc, hh⟩, hne⟩ := hpre
  have hlen : 0 < heap.length := by exact_mod_cast hne
  have hne' : heap ≠ [] := by cases heap <;> simp_all
  have hC : Comparable heap := comparable_iff.mp hc
  have hH : IsHeap heap := is_heap_iff.mp hh
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact is_heap_iff.mpr (heappop_isHeap hC hH hne')
  · show Converted.perm ((Converted.heappop heap).1 :: (Converted.heappop heap).2) heap = true
    exact perm_of_perm (heappop_perm heap hne')
  · show ((Converted.heappop heap).2.length : Int) = (heap.length : Int) - 1
    rw [heappop_length heap hne']
    omega
  · exact forall_pyRange_getItem (heappop_min_mem hC hH hne')
theorem heappop_correct :
    ∀ (heap : List αₚ),
      (PastaLean.pyTruthy (comparable heap) = true ∧ PastaLean.pyTruthy (is_heap heap) = true) ∧
          PastaLean.pyLen heap > (0 : Int) →
        let p'_ret := (heappop (heap : List αₚ)).run;
        let result := p'_ret.1;
        let p'post_heap := p'_ret.2;
        ((PastaLean.pyTruthy (is_heap p'post_heap) = true ∧
              PastaLean.pyTruthy (perm ([result] +ₚ p'post_heap) heap) = true) ∧
            PastaLean.pyLen p'post_heap = PastaLean.pyLen heap -ₚ (1 : Int)) ∧
          ∀ i ∈ PastaLean.pyIter (PastaLean.pyRange (PastaLean.pyLen p'post_heap)), result ≤ p'post_heap⦋i⦌ :=
  by
  intro heap hpre
  exact heappop_spec hpre

@[spec]
theorem heapreplace_spec :
    ⦃⌜(PastaLean.pyTruthy (comparable (heap +ₚ [item])) = true ∧ PastaLean.pyTruthy (is_heap heap) = true) ∧
          PastaLean.pyLen heap > (0 : Int)⌝⦄
      heapreplace (heap : List αₚ) item ⦃⇓p'_spec_ret =>
      ⌜let result := p'_spec_ret.1;
        let p'post_heap := p'_spec_ret.2;
        (PastaLean.pyTruthy (is_heap p'post_heap) = true ∧
            PastaLean.pyTruthy (perm ([result] +ₚ p'post_heap) (heap +ₚ [item])) = true) ∧
          PastaLean.pyLen p'post_heap = PastaLean.pyLen heap⌝⦄ :=
  by
  intro hpre
  simp only [pyTruthy, PyTruthy.truthy, pyAddList_eq, pyLen_list] at hpre
  obtain ⟨⟨hc, hh⟩, hne⟩ := hpre
  have hne' : 0 < heap.length := by exact_mod_cast hne
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact is_heap_iff.mpr (heapreplace_isHeap (comparable_setItem_zero (comparable_iff.mp hc) hne')
      (is_heap_iff.mp hh) hne')
  · show Converted.perm ((Converted.heapreplace heap item).1 :: (Converted.heapreplace heap item).2)
      (heap ++ [item]) = true
    exact perm_of_perm ((heapreplace_perm heap item hne').trans
      (List.perm_append_comm (l₁ := [item]) (l₂ := heap)))
  · show ((Converted.heapreplace heap item).2.length : Int) = (heap.length : Int)
    rw [heapreplace_length heap item hne']
theorem heapreplace_correct :
    ∀ (heap : List αₚ),
      ∀ item,
        (PastaLean.pyTruthy (comparable (heap +ₚ [item])) = true ∧ PastaLean.pyTruthy (is_heap heap) = true) ∧
            PastaLean.pyLen heap > (0 : Int) →
          let p'_ret := (heapreplace (heap : List αₚ) item).run;
          let result := p'_ret.1;
          let p'post_heap := p'_ret.2;
          (PastaLean.pyTruthy (is_heap p'post_heap) = true ∧
              PastaLean.pyTruthy (perm ([result] +ₚ p'post_heap) (heap +ₚ [item])) = true) ∧
            PastaLean.pyLen p'post_heap = PastaLean.pyLen heap :=
  by
  intro heap item hpre
  exact heapreplace_spec hpre

@[spec]
theorem heappushpop_spec :
    ⦃⌜True⌝⦄ heappushpop (heap : List αₚ) item ⦃⇓p'_spec_ret =>
      ⌜let result := p'_spec_ret.1;
        let p'post_heap := p'_spec_ret.2;
        PastaLean.pyTruthy (perm ([result] +ₚ p'post_heap) (heap +ₚ [item])) = true ∧
          PastaLean.pyLen p'post_heap = PastaLean.pyLen heap⌝⦄ :=
  by
  intro _
  refine ⟨?_, ?_⟩
  · show Converted.perm ((Converted.heappushpop heap item).1 :: (Converted.heappushpop heap item).2)
      (heap ++ [item]) = true
    exact perm_of_perm ((heappushpop_perm heap item).trans
      (List.perm_append_comm (l₁ := [item]) (l₂ := heap)))
  · show ((Converted.heappushpop heap item).2.length : Int) = (heap.length : Int)
    rw [heappushpop_length heap item]
theorem heappushpop_correct :
    ∀ (heap : List αₚ),
      ∀ item,
        let p'_ret := (heappushpop (heap : List αₚ) item).run;
        let result := p'_ret.1;
        let p'post_heap := p'_ret.2;
        PastaLean.pyTruthy (perm ([result] +ₚ p'post_heap) (heap +ₚ [item])) = true ∧
          PastaLean.pyLen p'post_heap = PastaLean.pyLen heap :=
  by
  intro heap item
  exact heappushpop_spec True.intro

@[spec]
theorem heapify_spec :
    ⦃⌜comparable x⌝⦄ heapify (x : List αₚ) ⦃⇓p'post_x =>
      ⌜(PastaLean.pyTruthy (is_heap p'post_x) = true ∧ PastaLean.pyTruthy (perm p'post_x x) = true) ∧
          PastaLean.pyLen p'post_x = PastaLean.pyLen x⌝⦄ :=
  by
  intro hpre
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact is_heap_iff.mpr (heapify_isHeap (comparable_iff.mp hpre))
  · show Converted.perm (Converted.heapify x) x = true
    exact perm_of_perm (heapify_perm x)
  · show ((Converted.heapify x).length : Int) = (x.length : Int)
    rw [heapify_length]
theorem heapify_correct :
    ∀ (x : List αₚ),
      comparable x →
        let p'post_x := (heapify (x : List αₚ)).run;
        (PastaLean.pyTruthy (is_heap p'post_x) = true ∧ PastaLean.pyTruthy (perm p'post_x x) = true) ∧
          PastaLean.pyLen p'post_x = PastaLean.pyLen x :=
  by
  intro x hpre
  exact heapify_spec hpre

@[spec]
theorem heapsort_spec :
    ⦃⌜comparable x⌝⦄ heapsort (x : List αₚ) ⦃⇓out =>
      ⌜PastaLean.pyTruthy (is_sorted out) = true ∧ PastaLean.pyTruthy (perm out x) = true⌝⦄ :=
  by
  mvcgen [heapsort, PastaLean.pyRange_forIn, PastaLean.pyRange_forIn_start] invariants
  · ⇓⟨cur, h, out⟩ =>
    ⌜let i := (cur.prefix.length : Int);
      ((((PastaLean.pyTruthy (is_heap h) = true ∧ PastaLean.pyTruthy (comparable h) = true) ∧
              PastaLean.pyTruthy (is_sorted out) = true) ∧
            PastaLean.pyTruthy (perm (out +ₚ h) x) = true) ∧
          PastaLean.pyLen out = i) ∧
        ∀ a ∈ PastaLean.pyIter (PastaLean.pyRange (PastaLean.pyLen out)),
          ∀ b ∈ PastaLean.pyIter (PastaLean.pyRange (PastaLean.pyLen h)), out⦋a⦌ ≤ h⦋b⦌⌝
  case vc2.pre =>
    rename_i hx hH hO hC
    have hC' : Comparable x := comparable_iff.mp hC
    have hp : List.Perm ((Converted.heapify x).run) x := heapify_perm x
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · show Converted.is_heap ((Converted.heapify x).run) = true
      exact is_heap_iff.mpr (heapify_isHeap hC')
    · show Converted.comparable ((Converted.heapify x).run) = true
      exact comparable_iff.mpr (comparable_sub hC' (fun y hy => hp.mem_iff.mp hy))
    · show Converted.is_sorted ([] : List αₚ) = true
      exact is_sorted_iff.mpr sortedI_nil
    · show Converted.perm ([] ++ (Converted.heapify x).run) x = true
      exact perm_of_perm (by simpa using hp)
    · rfl
    · have hnil : hO = ([] : List αₚ) := rfl
      rw [hnil]
      intro a ha
      simp [pyIter, PyIterable.toPyList, pyRange, pyLen_list] at ha
  case vc1.step =>
    rename_i hx0 hH0 hO0 hC0 pref cur suff hsplit b hb1 hb2 hpv hh1 hv hout hinv
    obtain ⟨⟨⟨⟨hA, hB⟩, hSo⟩, hPe⟩, hLe⟩ := hinv.1
    have hCross := hinv.2
    have hHeap : IsHeap b.1 := is_heap_iff.mp hA
    have hCmp : Comparable b.1 := comparable_iff.mp hB
    have hSort : SortedI b.2 := is_sorted_iff.mp hSo
    have hPerm : List.Perm (b.2 ++ b.1) x := perm_iff.mp hPe
    have hlen2 : b.2.length = pref.length := by simp [pyLen_list] at hLe; omega
    have hxlen : pref.length < x.length := by
      have := congrArg List.length hsplit
      simp [pyLen_list] at this
      omega
    have hne : b.1 ≠ [] := by
      have := hPerm.length_eq
      simp at this
      intro hcon
      rw [hcon] at this
      simp at this
      omega
    have hCrossE : ∀ a ∈ b.2, ∀ i ∈ pyIter (pyRange (pyLen b.1)), a ≤ b.1⦋i⦌ :=
      (forall_index_iff (P := fun y => ∀ i ∈ pyIter (pyRange (pyLen b.1)), y ≤ b.1⦋i⦌)).mp hCross
    have hCross' : ∀ a ∈ b.2, ∀ c ∈ b.1, a ≤ c := fun a ha c hc =>
      forall_index_iff.mp (hCrossE a ha) c hc
    have hpop : List.Perm ((Converted.heappop b.1).1 :: (Converted.heappop b.1).2) b.1 :=
      heappop_perm b.1 hne
    have hvmem : (Converted.heappop b.1).1 ∈ b.1 := hpop.mem_iff.mp (by simp)
    rw [show hout = b.2 ++ [(Converted.heappop b.1).1] from pyAppend_eq _ _,
        show hh1 = (Converted.heappop b.1).2 from rfl]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact is_heap_iff.mpr (heappop_isHeap hCmp hHeap hne)
    · exact comparable_iff.mpr (comparable_sub hCmp (heappop_snd_subset hne))
    · exact is_sorted_iff.mpr (sortedI_append hSort (fun a ha => hCross' a ha _ hvmem))
    · refine perm_of_perm ?_
      rw [show (b.2 ++ [(Converted.heappop b.1).1]) +ₚ (Converted.heappop b.1).2
            = b.2 ++ ((Converted.heappop b.1).1 :: (Converted.heappop b.1).2) by
            rw [pyAddList_eq]; simp]
      exact (hpop.append_left b.2).trans hPerm
    · show ((b.2 ++ [(Converted.heappop b.1).1]).length : Int) = ((pref ++ [cur]).length : Int)
      simp [hlen2]
    · refine (forall_index_iff (P := fun y =>
        ∀ i ∈ pyIter (pyRange (pyLen (Converted.heappop b.1).2)),
          y ≤ (Converted.heappop b.1).2⦋i⦌)).mpr (fun a ha =>
            forall_index_iff.mpr (fun c hc => ?_))
      rcases List.mem_append.mp ha with h | h
      · exact hCross' a h c (heappop_snd_subset hne c hc)
      · rw [List.mem_singleton.mp h]
        exact heappop_min_mem hCmp hHeap hne c hc
  case vc3.post.success =>
    rename_i hx0 hH0 hO0 hC0 r hr hinv
    obtain ⟨⟨⟨⟨-, -⟩, hs⟩, hd⟩, he⟩ := hinv.1
    have hP : List.Perm (r.2 ++ r.1) x := perm_iff.mp hd
    have hlen : r.2.length = x.length := by
      simp [pyLen_list] at he
      omega
    have hnil : r.1 = [] := by
      have := hP.length_eq
      simp at this
      exact List.length_eq_zero_iff.mp (by omega)
    exact ⟨hs, perm_of_perm (by simpa [hnil] using hP)⟩
theorem heapsort_correct :
    ∀ (x : List αₚ),
      comparable x →
        let out := (heapsort (x : List αₚ)).run;
        PastaLean.pyTruthy (is_sorted out) = true ∧ PastaLean.pyTruthy (perm out x) = true :=
  by
  intro x hpre
  exact heapsort_spec hpre


end Libraries.heapq.ConvertedSpec
