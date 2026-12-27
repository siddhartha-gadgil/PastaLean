import PastaLean.Imports
import TypeInfer.PyType
import TypeInfer.Theorem.JoinSimp

/-!
# Commutativity and associativity of the type-lattice join

Main results: **`join_comm`** (`a ⊔ b = b ⊔ a`) and **`join_assoc`** (`(a ⊔ b) ⊔ c = a ⊔ (b ⊔ c)`),
both on the FULL lattice. Associativity is by far the slowest proof in the development: it case-splits
over all constructor *triples* (~3400 goals), so it lives in this file and can be (re)built on demand
without holding up the rest of `TypeInfer.Theorem`.

Most triples close with a two-line `simp`; the `Optional`-absorption triples (which reassociate a
recursive `join` under the `opt` combinator, needing the IH and commutativity) are handled by the
`jsolve` fixpoint macro below. The `tuple`/`tuple`/`tuple` and `fn`/`fn`/`fn` triples reassociate a
length-indexed zip-map and get their own dedicated proofs via `zip_map_assoc`.

This file also owns the `⊥`/`⊤` simp lemmas (`join_unknown_*`, `join_any_*`) and `sizeOf_pos`, which
the associativity `grind`/`jsolve` need and the rest of the development reuses.

No `maxHeartbeats` cap: the triple split is genuinely long-running. `0` means unlimited.
-/

namespace TypeInfer.PyType

set_option maxHeartbeats 0

theorem sizeOf_pos (a : PyType) : 0 < sizeOf a := by cases a <;> simp

/-! ### ⊥ = `unknown` is the identity, ⊤ = `any` is absorbing -/

@[simp, joinLat] theorem join_unknown_left (a : PyType) : join .unknown a = a := by cases a <;> simp [join]
@[simp, joinLat] theorem join_unknown_right (a : PyType) : join a .unknown = a := by cases a <;> simp [join]
@[simp, joinLat] theorem join_any_left (a : PyType) : join .any a = .any := by cases a <;> simp [join]
@[simp, joinLat] theorem join_any_right (a : PyType) : join a .any = .any := by cases a <;> simp [join]

/-! ### Commutativity (needed by the associativity `grind`) -/

/-- Class-name equality is symmetric (needed for the `cls`/`cls` fallback of `join`). -/
theorem beq_comm_cls (n m : String) : (n == m) = (m == n) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm

/-- A zip-map is unchanged by swapping the two lists, when the operation commutes at every index. -/
theorem zip_map_swap {α} (as bs : List PyType) (f : PyType → PyType → α) (hlen : as.length = bs.length)
    (hf : ∀ i (h1 : i < as.length) (h2 : i < bs.length), f as[i] bs[i] = f bs[i] as[i]) :
    (as.zip bs).attach.map (fun x : {p // p ∈ as.zip bs} => f x.1.1 x.1.2)
    = (bs.zip as).attach.map (fun x : {p // p ∈ bs.zip as} => f x.1.1 x.1.2) := by
  apply List.ext_getElem
  · simp [hlen]
  · grind only [= List.length_map, = List.getElem_map, = List.length_attach, = List.getElem_attach,
    = List.length_zip, = List.getElem_zip]

private theorem join_comm_aux : ∀ (n : Nat) (a b : PyType), sizeOf a + sizeOf b ≤ n →
    join a b = join b a := by
  intro n
  induction n with
  | zero => intro a b h; have := sizeOf_pos a; omega
  | succ n ih =>
    intro a b hn
    cases a <;> cases b <;>
      try (first
            | rfl
            | (simp [join, beq]; done)
            | (rw [join, join]; rw [ih _ _ (by
                simp only [PyType.list.sizeOf_spec, PyType.set.sizeOf_spec, PyType.opt.sizeOf_spec]
                  at hn; omega)]))
    case cls.cls n m =>
      grind only [join, beq]
    case dict.dict k1 v1 k2 v2 =>
      simp only [join]
      rw [ih k1 k2 (by simp only [PyType.dict.sizeOf_spec] at hn; omega),
          ih v1 v2 (by simp only [PyType.dict.sizeOf_spec] at hn; omega)]
    case tuple.tuple as bs =>
      simp only [join]
      by_cases hl : as.length = bs.length
      · rw [if_pos (by simpa using hl), if_pos (by simpa using hl.symm)]; congr 1
        apply zip_map_swap as bs _ hl
        intro i h1 h2
        refine ih as[i] bs[i] ?_
        have := List.sizeOf_lt_of_mem (List.getElem_mem (l := as) h1)
        have := List.sizeOf_lt_of_mem (List.getElem_mem (l := bs) h2)
        simp only [PyType.tuple.sizeOf_spec] at hn; omega
      · rw [if_neg (by simpa using hl), if_neg (by simpa using fun h => hl h.symm)]
    case fn.fn as r1 bs r2 =>
      simp only [join]
      by_cases hl : as.length = bs.length
      · rw [if_pos (by simpa using hl), if_pos (by simpa using hl.symm)]
        rw [ih r1 r2 (by simp only [PyType.fn.sizeOf_spec] at hn; omega)]; congr 1
        apply zip_map_swap as bs _ hl
        intro i h1 h2
        refine ih as[i] bs[i] ?_
        have := List.sizeOf_lt_of_mem (List.getElem_mem (l := as) h1)
        have := List.sizeOf_lt_of_mem (List.getElem_mem (l := bs) h2)
        simp only [PyType.fn.sizeOf_spec] at hn; omega
      · rw [if_neg (by simpa using hl), if_neg (by simpa using fun h => hl h.symm)]

--------------------------------------- LANDMARK ---------------------------------------
/-- **Commutativity** of the lattice join: `a ⊔ b = b ⊔ a`. -/
theorem join_comm (a b : PyType) : join a b = join b a :=
  join_comm_aux (sizeOf a + sizeOf b) a b (Nat.le_refl _)
--------------------------------------- LANDMARK ---------------------------------------

/-! ### The `opt` rungs of `join`, as directed rewrites

Every rung of `join` that introduces `Optional` is stated here as a left-to-right rewrite in the
operands' natural order, and `optWrap` is shown to commute with `join` on each constructor. The
associativity dispatcher below then rewrites these goals instead of searching for the same facts.
-/

/-- `opt`, except that `Optional[Any]` collapses to `Any` — the wrapper every `opt` rung applies. -/
def optWrap : PyType → PyType
  | .any => .any
  | j => .opt j

@[joinLat] theorem join_opt_int_right (Y : PyType) :
    join (.int) (.opt Y) = optWrap (join (.int) Y) := by
  rw [join_comm (.int) Y]; simp only [join, optWrap]; rfl
@[joinLat] theorem join_opt_int_left (Y : PyType) :
    join (.opt Y) (.int) = optWrap (join Y (.int)) := by
  simp only [join, optWrap]; rfl
@[joinLat] theorem join_none_int : join .none (.int) = .opt (.int) := by simp only [join]
@[joinLat] theorem join_int_none : join (.int) .none = .opt (.int) := by simp only [join]
@[joinLat] theorem join_optWrap_int_right (j : PyType) :
    join (.int) (optWrap j) = optWrap (join (.int) j) := by
  cases j <;> simp only [optWrap, join_opt_int_right, join_any_right]
@[joinLat] theorem join_optWrap_int_left (j : PyType) :
    join (optWrap j) (.int) = optWrap (join j (.int)) := by
  cases j <;> simp only [optWrap, join_opt_int_left, join_any_left]
@[joinLat] theorem join_opt_bool_right (Y : PyType) :
    join (.bool) (.opt Y) = optWrap (join (.bool) Y) := by
  rw [join_comm (.bool) Y]; simp only [join, optWrap]; rfl
@[joinLat] theorem join_opt_bool_left (Y : PyType) :
    join (.opt Y) (.bool) = optWrap (join Y (.bool)) := by
  simp only [join, optWrap]; rfl
@[joinLat] theorem join_none_bool : join .none (.bool) = .opt (.bool) := by simp only [join]
@[joinLat] theorem join_bool_none : join (.bool) .none = .opt (.bool) := by simp only [join]
@[joinLat] theorem join_optWrap_bool_right (j : PyType) :
    join (.bool) (optWrap j) = optWrap (join (.bool) j) := by
  cases j <;> simp only [optWrap, join_opt_bool_right, join_any_right]
@[joinLat] theorem join_optWrap_bool_left (j : PyType) :
    join (optWrap j) (.bool) = optWrap (join j (.bool)) := by
  cases j <;> simp only [optWrap, join_opt_bool_left, join_any_left]
@[joinLat] theorem join_opt_str_right (Y : PyType) :
    join (.str) (.opt Y) = optWrap (join (.str) Y) := by
  rw [join_comm (.str) Y]; simp only [join, optWrap]; rfl
@[joinLat] theorem join_opt_str_left (Y : PyType) :
    join (.opt Y) (.str) = optWrap (join Y (.str)) := by
  simp only [join, optWrap]; rfl
@[joinLat] theorem join_none_str : join .none (.str) = .opt (.str) := by simp only [join]
@[joinLat] theorem join_str_none : join (.str) .none = .opt (.str) := by simp only [join]
@[joinLat] theorem join_optWrap_str_right (j : PyType) :
    join (.str) (optWrap j) = optWrap (join (.str) j) := by
  cases j <;> simp only [optWrap, join_opt_str_right, join_any_right]
@[joinLat] theorem join_optWrap_str_left (j : PyType) :
    join (optWrap j) (.str) = optWrap (join j (.str)) := by
  cases j <;> simp only [optWrap, join_opt_str_left, join_any_left]
@[joinLat] theorem join_opt_float_right (Y : PyType) :
    join (.float) (.opt Y) = optWrap (join (.float) Y) := by
  rw [join_comm (.float) Y]; simp only [join, optWrap]; rfl
@[joinLat] theorem join_opt_float_left (Y : PyType) :
    join (.opt Y) (.float) = optWrap (join Y (.float)) := by
  simp only [join, optWrap]; rfl
@[joinLat] theorem join_none_float : join .none (.float) = .opt (.float) := by simp only [join]
@[joinLat] theorem join_float_none : join (.float) .none = .opt (.float) := by simp only [join]
@[joinLat] theorem join_optWrap_float_right (j : PyType) :
    join (.float) (optWrap j) = optWrap (join (.float) j) := by
  cases j <;> simp only [optWrap, join_opt_float_right, join_any_right]
@[joinLat] theorem join_optWrap_float_left (j : PyType) :
    join (optWrap j) (.float) = optWrap (join j (.float)) := by
  cases j <;> simp only [optWrap, join_opt_float_left, join_any_left]
@[joinLat] theorem join_opt_list_right (e : PyType) (Y : PyType) :
    join (.list e) (.opt Y) = optWrap (join (.list e) Y) := by
  rw [join_comm (.list e) Y]; simp only [join, optWrap]; rfl
@[joinLat] theorem join_opt_list_left (e : PyType) (Y : PyType) :
    join (.opt Y) (.list e) = optWrap (join Y (.list e)) := by
  simp only [join, optWrap]; rfl
@[joinLat] theorem join_none_list (e : PyType) : join .none (.list e) = .opt (.list e) := by simp only [join]
@[joinLat] theorem join_list_none (e : PyType) : join (.list e) .none = .opt (.list e) := by simp only [join]
@[joinLat] theorem join_optWrap_list_right (e : PyType) (j : PyType) :
    join (.list e) (optWrap j) = optWrap (join (.list e) j) := by
  cases j <;> simp only [optWrap, join_opt_list_right, join_any_right]
@[joinLat] theorem join_optWrap_list_left (e : PyType) (j : PyType) :
    join (optWrap j) (.list e) = optWrap (join j (.list e)) := by
  cases j <;> simp only [optWrap, join_opt_list_left, join_any_left]
@[joinLat] theorem join_opt_set_right (e : PyType) (Y : PyType) :
    join (.set e) (.opt Y) = optWrap (join (.set e) Y) := by
  rw [join_comm (.set e) Y]; simp only [join, optWrap]; rfl
@[joinLat] theorem join_opt_set_left (e : PyType) (Y : PyType) :
    join (.opt Y) (.set e) = optWrap (join Y (.set e)) := by
  simp only [join, optWrap]; rfl
@[joinLat] theorem join_none_set (e : PyType) : join .none (.set e) = .opt (.set e) := by simp only [join]
@[joinLat] theorem join_set_none (e : PyType) : join (.set e) .none = .opt (.set e) := by simp only [join]
@[joinLat] theorem join_optWrap_set_right (e : PyType) (j : PyType) :
    join (.set e) (optWrap j) = optWrap (join (.set e) j) := by
  cases j <;> simp only [optWrap, join_opt_set_right, join_any_right]
@[joinLat] theorem join_optWrap_set_left (e : PyType) (j : PyType) :
    join (optWrap j) (.set e) = optWrap (join j (.set e)) := by
  cases j <;> simp only [optWrap, join_opt_set_left, join_any_left]
@[joinLat] theorem join_opt_tuple_right (es : List PyType) (Y : PyType) :
    join (.tuple es) (.opt Y) = optWrap (join (.tuple es) Y) := by
  rw [join_comm (.tuple es) Y]; simp only [join, optWrap]; rfl
@[joinLat] theorem join_opt_tuple_left (es : List PyType) (Y : PyType) :
    join (.opt Y) (.tuple es) = optWrap (join Y (.tuple es)) := by
  simp only [join, optWrap]; rfl
@[joinLat] theorem join_none_tuple (es : List PyType) : join .none (.tuple es) = .opt (.tuple es) := by simp only [join]
@[joinLat] theorem join_tuple_none (es : List PyType) : join (.tuple es) .none = .opt (.tuple es) := by simp only [join]
@[joinLat] theorem join_optWrap_tuple_right (es : List PyType) (j : PyType) :
    join (.tuple es) (optWrap j) = optWrap (join (.tuple es) j) := by
  cases j <;> simp only [optWrap, join_opt_tuple_right, join_any_right]
@[joinLat] theorem join_optWrap_tuple_left (es : List PyType) (j : PyType) :
    join (optWrap j) (.tuple es) = optWrap (join j (.tuple es)) := by
  cases j <;> simp only [optWrap, join_opt_tuple_left, join_any_left]
@[joinLat] theorem join_opt_dict_right (k v : PyType) (Y : PyType) :
    join (.dict k v) (.opt Y) = optWrap (join (.dict k v) Y) := by
  rw [join_comm (.dict k v) Y]; simp only [join, optWrap]; rfl
@[joinLat] theorem join_opt_dict_left (k v : PyType) (Y : PyType) :
    join (.opt Y) (.dict k v) = optWrap (join Y (.dict k v)) := by
  simp only [join, optWrap]; rfl
@[joinLat] theorem join_none_dict (k v : PyType) : join .none (.dict k v) = .opt (.dict k v) := by simp only [join]
@[joinLat] theorem join_dict_none (k v : PyType) : join (.dict k v) .none = .opt (.dict k v) := by simp only [join]
@[joinLat] theorem join_optWrap_dict_right (k v : PyType) (j : PyType) :
    join (.dict k v) (optWrap j) = optWrap (join (.dict k v) j) := by
  cases j <;> simp only [optWrap, join_opt_dict_right, join_any_right]
@[joinLat] theorem join_optWrap_dict_left (k v : PyType) (j : PyType) :
    join (optWrap j) (.dict k v) = optWrap (join j (.dict k v)) := by
  cases j <;> simp only [optWrap, join_opt_dict_left, join_any_left]
@[joinLat] theorem join_opt_cls_right (n : String) (Y : PyType) :
    join (.cls n) (.opt Y) = optWrap (join (.cls n) Y) := by
  rw [join_comm (.cls n) Y]; simp only [join, optWrap]; rfl
@[joinLat] theorem join_opt_cls_left (n : String) (Y : PyType) :
    join (.opt Y) (.cls n) = optWrap (join Y (.cls n)) := by
  simp only [join, optWrap]; rfl
@[joinLat] theorem join_none_cls (n : String) : join .none (.cls n) = .opt (.cls n) := by simp only [join]
@[joinLat] theorem join_cls_none (n : String) : join (.cls n) .none = .opt (.cls n) := by simp only [join]
@[joinLat] theorem join_optWrap_cls_right (n : String) (j : PyType) :
    join (.cls n) (optWrap j) = optWrap (join (.cls n) j) := by
  cases j <;> simp only [optWrap, join_opt_cls_right, join_any_right]
@[joinLat] theorem join_optWrap_cls_left (n : String) (j : PyType) :
    join (optWrap j) (.cls n) = optWrap (join j (.cls n)) := by
  cases j <;> simp only [optWrap, join_opt_cls_left, join_any_left]
@[joinLat] theorem join_opt_fn_right (as : List PyType) (r : PyType) (Y : PyType) :
    join (.fn as r) (.opt Y) = optWrap (join (.fn as r) Y) := by
  rw [join_comm (.fn as r) Y]; simp only [join, optWrap]; rfl
@[joinLat] theorem join_opt_fn_left (as : List PyType) (r : PyType) (Y : PyType) :
    join (.opt Y) (.fn as r) = optWrap (join Y (.fn as r)) := by
  simp only [join, optWrap]; rfl
@[joinLat] theorem join_none_fn (as : List PyType) (r : PyType) : join .none (.fn as r) = .opt (.fn as r) := by simp only [join]
@[joinLat] theorem join_fn_none (as : List PyType) (r : PyType) : join (.fn as r) .none = .opt (.fn as r) := by simp only [join]
@[joinLat] theorem join_optWrap_fn_right (as : List PyType) (r : PyType) (j : PyType) :
    join (.fn as r) (optWrap j) = optWrap (join (.fn as r) j) := by
  cases j <;> simp only [optWrap, join_opt_fn_right, join_any_right]
@[joinLat] theorem join_optWrap_fn_left (as : List PyType) (r : PyType) (j : PyType) :
    join (optWrap j) (.fn as r) = optWrap (join j (.fn as r)) := by
  cases j <;> simp only [optWrap, join_opt_fn_left, join_any_left]
@[joinLat] theorem join_opt_opt (a b : PyType) :
    join (.opt a) (.opt b) = optWrap (join a b) := by simp only [join, optWrap]; rfl
@[joinLat] theorem join_opt_none (a : PyType) : join (.opt a) .none = .opt a := by simp only [join]
@[joinLat] theorem join_none_opt (a : PyType) : join .none (.opt a) = .opt a := by simp only [join]
@[joinLat] theorem join_none_none : join .none .none = .none := by simp only [join]
@[joinLat] theorem join_optWrap_optWrap (i j : PyType) :
    join (optWrap i) (optWrap j) = optWrap (join i j) := by
  cases i <;> cases j <;> simp only [optWrap, join_opt_opt, join_any_left, join_any_right]
@[joinLat] theorem join_none_optWrap (j : PyType) : join .none (optWrap j) = optWrap j := by
  cases j <;> simp only [optWrap, join_none_opt, join_any_right]
@[joinLat] theorem join_optWrap_none (j : PyType) : join (optWrap j) .none = optWrap j := by
  cases j <;> simp only [optWrap, join_opt_none, join_any_left]

@[joinLat] theorem optWrap_any : optWrap .any = .any := rfl
@[joinLat] theorem join_opt_optWrap (a j : PyType) :
    join (.opt a) (optWrap j) = optWrap (join a j) := by
  cases j <;> simp only [optWrap, join_opt_opt, join_any_right]
@[joinLat] theorem join_optWrap_opt (j a : PyType) :
    join (optWrap j) (.opt a) = optWrap (join j a) := by
  cases j <;> simp only [optWrap, join_opt_opt, join_any_left]


/-! ### Plain-constructor joins

Closed forms for every pair of non-`opt`, non-`none` constructors, so the associativity
dispatcher never has to unfold `join`'s 24 overlapping equations on a plain triple. -/

@[joinPlain] theorem join_int_str :
    join (.int) (.str) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_int_list (ye : PyType) :
    join (.int) (.list ye) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_int_set (ye : PyType) :
    join (.int) (.set ye) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_int_tuple (ys : List PyType) :
    join (.int) (.tuple ys) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_int_dict (yk : PyType) (yv : PyType) :
    join (.int) (.dict yk yv) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_int_cls (yn : String) :
    join (.int) (.cls yn) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_int_fn (ya : List PyType) (yr : PyType) :
    join (.int) (.fn ya yr) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_bool_str :
    join (.bool) (.str) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_bool_list (ye : PyType) :
    join (.bool) (.list ye) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_bool_set (ye : PyType) :
    join (.bool) (.set ye) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_bool_tuple (ys : List PyType) :
    join (.bool) (.tuple ys) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_bool_dict (yk : PyType) (yv : PyType) :
    join (.bool) (.dict yk yv) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_bool_cls (yn : String) :
    join (.bool) (.cls yn) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_bool_fn (ya : List PyType) (yr : PyType) :
    join (.bool) (.fn ya yr) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_str_int :
    join (.str) (.int) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_str_bool :
    join (.str) (.bool) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_str_float :
    join (.str) (.float) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_str_list (ye : PyType) :
    join (.str) (.list ye) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_str_set (ye : PyType) :
    join (.str) (.set ye) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_str_tuple (ys : List PyType) :
    join (.str) (.tuple ys) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_str_dict (yk : PyType) (yv : PyType) :
    join (.str) (.dict yk yv) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_str_cls (yn : String) :
    join (.str) (.cls yn) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_str_fn (ya : List PyType) (yr : PyType) :
    join (.str) (.fn ya yr) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_float_str :
    join (.float) (.str) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_float_list (ye : PyType) :
    join (.float) (.list ye) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_float_set (ye : PyType) :
    join (.float) (.set ye) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_float_tuple (ys : List PyType) :
    join (.float) (.tuple ys) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_float_dict (yk : PyType) (yv : PyType) :
    join (.float) (.dict yk yv) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_float_cls (yn : String) :
    join (.float) (.cls yn) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_float_fn (ya : List PyType) (yr : PyType) :
    join (.float) (.fn ya yr) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_list_int (xe : PyType) :
    join (.list xe) (.int) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_list_bool (xe : PyType) :
    join (.list xe) (.bool) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_list_str (xe : PyType) :
    join (.list xe) (.str) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_list_float (xe : PyType) :
    join (.list xe) (.float) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_list_set (xe : PyType) (ye : PyType) :
    join (.list xe) (.set ye) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_list_tuple (xe : PyType) (ys : List PyType) :
    join (.list xe) (.tuple ys) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_list_dict (xe : PyType) (yk : PyType) (yv : PyType) :
    join (.list xe) (.dict yk yv) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_list_cls (xe : PyType) (yn : String) :
    join (.list xe) (.cls yn) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_list_fn (xe : PyType) (ya : List PyType) (yr : PyType) :
    join (.list xe) (.fn ya yr) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_set_int (xe : PyType) :
    join (.set xe) (.int) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_set_bool (xe : PyType) :
    join (.set xe) (.bool) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_set_str (xe : PyType) :
    join (.set xe) (.str) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_set_float (xe : PyType) :
    join (.set xe) (.float) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_set_list (xe : PyType) (ye : PyType) :
    join (.set xe) (.list ye) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_set_tuple (xe : PyType) (ys : List PyType) :
    join (.set xe) (.tuple ys) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_set_dict (xe : PyType) (yk : PyType) (yv : PyType) :
    join (.set xe) (.dict yk yv) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_set_cls (xe : PyType) (yn : String) :
    join (.set xe) (.cls yn) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_set_fn (xe : PyType) (ya : List PyType) (yr : PyType) :
    join (.set xe) (.fn ya yr) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_tuple_int (xs : List PyType) :
    join (.tuple xs) (.int) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_tuple_bool (xs : List PyType) :
    join (.tuple xs) (.bool) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_tuple_str (xs : List PyType) :
    join (.tuple xs) (.str) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_tuple_float (xs : List PyType) :
    join (.tuple xs) (.float) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_tuple_list (xs : List PyType) (ye : PyType) :
    join (.tuple xs) (.list ye) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_tuple_set (xs : List PyType) (ye : PyType) :
    join (.tuple xs) (.set ye) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_tuple_dict (xs : List PyType) (yk : PyType) (yv : PyType) :
    join (.tuple xs) (.dict yk yv) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_tuple_cls (xs : List PyType) (yn : String) :
    join (.tuple xs) (.cls yn) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_tuple_fn (xs : List PyType) (ya : List PyType) (yr : PyType) :
    join (.tuple xs) (.fn ya yr) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_dict_int (xk : PyType) (xv : PyType) :
    join (.dict xk xv) (.int) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_dict_bool (xk : PyType) (xv : PyType) :
    join (.dict xk xv) (.bool) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_dict_str (xk : PyType) (xv : PyType) :
    join (.dict xk xv) (.str) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_dict_float (xk : PyType) (xv : PyType) :
    join (.dict xk xv) (.float) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_dict_list (xk : PyType) (xv : PyType) (ye : PyType) :
    join (.dict xk xv) (.list ye) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_dict_set (xk : PyType) (xv : PyType) (ye : PyType) :
    join (.dict xk xv) (.set ye) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_dict_tuple (xk : PyType) (xv : PyType) (ys : List PyType) :
    join (.dict xk xv) (.tuple ys) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_dict_cls (xk : PyType) (xv : PyType) (yn : String) :
    join (.dict xk xv) (.cls yn) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_dict_fn (xk : PyType) (xv : PyType) (ya : List PyType) (yr : PyType) :
    join (.dict xk xv) (.fn ya yr) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_cls_int (xn : String) :
    join (.cls xn) (.int) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_cls_bool (xn : String) :
    join (.cls xn) (.bool) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_cls_str (xn : String) :
    join (.cls xn) (.str) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_cls_float (xn : String) :
    join (.cls xn) (.float) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_cls_list (xn : String) (ye : PyType) :
    join (.cls xn) (.list ye) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_cls_set (xn : String) (ye : PyType) :
    join (.cls xn) (.set ye) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_cls_tuple (xn : String) (ys : List PyType) :
    join (.cls xn) (.tuple ys) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_cls_dict (xn : String) (yk : PyType) (yv : PyType) :
    join (.cls xn) (.dict yk yv) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_cls_fn (xn : String) (ya : List PyType) (yr : PyType) :
    join (.cls xn) (.fn ya yr) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_fn_int (xa : List PyType) (xr : PyType) :
    join (.fn xa xr) (.int) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_fn_bool (xa : List PyType) (xr : PyType) :
    join (.fn xa xr) (.bool) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_fn_str (xa : List PyType) (xr : PyType) :
    join (.fn xa xr) (.str) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_fn_float (xa : List PyType) (xr : PyType) :
    join (.fn xa xr) (.float) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_fn_list (xa : List PyType) (xr : PyType) (ye : PyType) :
    join (.fn xa xr) (.list ye) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_fn_set (xa : List PyType) (xr : PyType) (ye : PyType) :
    join (.fn xa xr) (.set ye) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_fn_tuple (xa : List PyType) (xr : PyType) (ys : List PyType) :
    join (.fn xa xr) (.tuple ys) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_fn_dict (xa : List PyType) (xr : PyType) (yk : PyType) (yv : PyType) :
    join (.fn xa xr) (.dict yk yv) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]
@[joinPlain] theorem join_fn_cls (xa : List PyType) (xr : PyType) (yn : String) :
    join (.fn xa xr) (.cls yn) = .any := by simp only [join, beq, reduceCtorEq, reduceIte]

@[joinPlain] theorem join_int_bool : join (.int) (.bool) = .int := by simp only [join]
@[joinPlain] theorem join_bool_int : join (.bool) (.int) = .int := by simp only [join]
@[joinPlain] theorem join_int_float : join (.int) (.float) = .float := by simp only [join]
@[joinPlain] theorem join_float_int : join (.float) (.int) = .float := by simp only [join]
@[joinPlain] theorem join_bool_float : join (.bool) (.float) = .float := by simp only [join]
@[joinPlain] theorem join_float_bool : join (.float) (.bool) = .float := by simp only [join]

@[joinPlain] theorem join_int_self : join (.int) (.int) = .int := by simp only [join, beq, reduceIte]
@[joinPlain] theorem join_bool_self : join (.bool) (.bool) = .bool := by simp only [join, beq, reduceIte]
@[joinPlain] theorem join_str_self : join (.str) (.str) = .str := by simp only [join, beq, reduceIte]
@[joinPlain] theorem join_float_self : join (.float) (.float) = .float := by simp only [join, beq, reduceIte]

/-! ### Associativity -/

/-- The index-wise `join` of two lists — the payload of `join (tuple as) (tuple bs)` (and of `fn`). -/
abbrev Z (as bs : List PyType) : List PyType :=
  (as.zip bs).attach.map (fun x : {p // p ∈ as.zip bs} => join x.1.1 x.1.2)

theorem z_length (as bs : List PyType) : (Z as bs).length = min as.length bs.length := by
  simp [Z, List.length_zip]

theorem join_tuple_eq {as bs : List PyType} (h : as.length = bs.length) :
    join (tuple as) (tuple bs) = tuple (Z as bs) := by
  simp only [join]; rw [if_pos (by simpa using h)]

theorem join_tuple_ne {as bs : List PyType} (h : as.length ≠ bs.length) :
    join (tuple as) (tuple bs) = any := by
  simp only [join]; rw [if_neg (by simpa using h)]

theorem join_fn_eq {as bs : List PyType} {r1 r2 : PyType} (h : as.length = bs.length) :
    join (fn as r1) (fn bs r2) = fn (Z as bs) (join r1 r2) := by
  simp only [join]; rw [if_pos (by simpa using h)]

theorem join_fn_ne {as bs : List PyType} {r1 r2 : PyType} (h : as.length ≠ bs.length) :
    join (fn as r1) (fn bs r2) = any := by
  simp only [join]; rw [if_neg (by simpa using h)]

/-- Reassociate an index-wise `join`, given index-wise associativity. -/
theorem zip_map_assoc (as bs cs : List PyType)
    (hab : as.length = bs.length) (hbc : bs.length = cs.length)
    (hf : ∀ i (h1 : i < as.length) (h2 : i < bs.length) (h3 : i < cs.length),
       join (join as[i] bs[i]) cs[i] = join as[i] (join bs[i] cs[i])) :
    Z (Z as bs) cs = Z as (Z bs cs) := by
  apply List.ext_getElem
  · simp only [z_length]; omega
  · intro i h1 h2
    simp only [Z] at *
    grind only [= List.length_map, = List.getElem_map, = List.length_attach, = List.getElem_attach,
      = List.length_zip, = List.getElem_zip]

/-- `Z` is symmetric: the zip truncates to the same length either way and `join` commutes per index.
Needed by the `opt`+`tuple`/`fn`+`none` triples, whose two groupings differ by a swapped zip. -/
theorem Z_comm (as bs : List PyType) : Z as bs = Z bs as := by
  apply List.ext_getElem
  · simp only [Z, List.length_map, List.length_attach, List.length_zip, Nat.min_comm]
  · intro i h1 h2
    simp only [Z] at *
    grind only [= List.length_map, = List.getElem_map, = List.length_attach, = List.getElem_attach,
      = List.length_zip, = List.getElem_zip, join_comm]

/-! The `opt`-absorption triples where two of the three types share a container head reduce (after the
combinator's `match`) to needing that `join a (C x) = any` is *independent of the element* `x` (given
equal lengths, for `tuple`/`fn`). Each of these is a strong induction on `a` recursing through `opt`. -/

theorem list_any_indep_aux (x y : PyType) : ∀ (n : Nat) (a : PyType), sizeOf a ≤ n →
    join a (list x) = any → join a (list y) = any := by
  intro n
  induction n with
  | zero => intro a hle _; have := sizeOf_pos a; omega
  | succ n ih =>
    intro a hle h
    cases a with
    | opt w =>
      simp only [join] at h ⊢
      have hx : join w (list x) = any := by split at h <;> simp_all
      rw [ih w (by simp only [opt.sizeOf_spec] at hle; omega) hx]
    | _ => simp_all [join, beq, reduceCtorEq]

theorem list_any_indep (a x y : PyType) (h : join a (list x) = any) : join a (list y) = any :=
  list_any_indep_aux x y (sizeOf a) a (Nat.le_refl _) h

theorem set_any_indep_aux (x y : PyType) : ∀ (n : Nat) (a : PyType), sizeOf a ≤ n →
    join a (set x) = any → join a (set y) = any := by
  intro n
  induction n with
  | zero => intro a hle _; have := sizeOf_pos a; omega
  | succ n ih =>
    intro a hle h
    cases a with
    | opt w =>
      simp only [join] at h ⊢
      have hx : join w (set x) = any := by split at h <;> simp_all
      rw [ih w (by simp only [opt.sizeOf_spec] at hle; omega) hx]
    | _ => simp_all [join, beq, reduceCtorEq]

theorem set_any_indep (a x y : PyType) (h : join a (set x) = any) : join a (set y) = any :=
  set_any_indep_aux x y (sizeOf a) a (Nat.le_refl _) h

theorem dict_any_indep_aux (k1 v1 k2 v2 : PyType) : ∀ (n : Nat) (a : PyType), sizeOf a ≤ n →
    join a (dict k1 v1) = any → join a (dict k2 v2) = any := by
  intro n
  induction n with
  | zero => intro a hle _; have := sizeOf_pos a; omega
  | succ n ih =>
    intro a hle h
    cases a with
    | opt w =>
      simp only [join] at h ⊢
      have hx : join w (dict k1 v1) = any := by split at h <;> simp_all
      rw [ih w (by simp only [opt.sizeOf_spec] at hle; omega) hx]
    | _ => simp_all [join, beq, reduceCtorEq]

theorem dict_any_indep (a k1 v1 k2 v2 : PyType) (h : join a (dict k1 v1) = any) :
    join a (dict k2 v2) = any :=
  dict_any_indep_aux k1 v1 k2 v2 (sizeOf a) a (Nat.le_refl _) h

theorem tuple_any_indep_aux (L1 L2 : List PyType) (hl : L1.length = L2.length) :
    ∀ (n : Nat) (a : PyType), sizeOf a ≤ n →
    join a (tuple L1) = any → join a (tuple L2) = any := by
  intro n
  induction n with
  | zero => intro a hle _; have := sizeOf_pos a; omega
  | succ n ih =>
    intro a hle h
    cases a with
    | opt w =>
      simp only [join] at h ⊢
      have hx : join w (tuple L1) = any := by split at h <;> simp_all
      rw [ih w (by simp only [opt.sizeOf_spec] at hle; omega) hx]
    | tuple L' =>
      simp only [join, beq_iff_eq, hl] at h ⊢
      split at h <;> split <;> first | rfl | simp_all
    | _ => simp_all [join, beq, reduceCtorEq]

theorem tuple_any_indep (a : PyType) (L1 L2 : List PyType) (hl : L1.length = L2.length)
    (h : join a (tuple L1) = any) : join a (tuple L2) = any :=
  tuple_any_indep_aux L1 L2 hl (sizeOf a) a (Nat.le_refl _) h

theorem fn_any_indep_aux (A1 : List PyType) (r1 : PyType) (A2 : List PyType) (r2 : PyType)
    (hl : A1.length = A2.length) : ∀ (n : Nat) (a : PyType), sizeOf a ≤ n →
    join a (fn A1 r1) = any → join a (fn A2 r2) = any := by
  intro n
  induction n with
  | zero => intro a hle _; have := sizeOf_pos a; omega
  | succ n ih =>
    intro a hle h
    cases a with
    | opt w =>
      simp only [join] at h ⊢
      have hx : join w (fn A1 r1) = any := by split at h <;> simp_all
      rw [ih w (by simp only [opt.sizeOf_spec] at hle; omega) hx]
    | fn A' r' =>
      simp only [join, beq_iff_eq, hl] at h ⊢
      split at h <;> split <;> first | rfl | simp_all
    | _ => simp_all [join, beq, reduceCtorEq]

theorem fn_any_indep (a : PyType) (A1 : List PyType) (r1 : PyType) (A2 : List PyType) (r2 : PyType)
    (hl : A1.length = A2.length) (h : join a (fn A1 r1) = any) : join a (fn A2 r2) = any :=
  fn_any_indep_aux A1 r1 A2 r2 hl (sizeOf a) a (Nat.le_refl _) h

-- Fixpoint tactic for the `Optional`-absorption triples: reassociate via `ih`, reduce the `join`
-- combinators (incl. `reduceIte` for the `beq` catch-all), split residual `if`s, then finish with a
-- forward-`ih`, backward-`ih`, or `grind [join_comm]` attempt. `hygiene false` lets the macro capture
-- the proof's local `ih`; `disch := omega` discharges each `ih` size premise from `hn`.
/-! ## Deterministic replacement for the `grind` fallback of `jsolve` -/

@[joinLat] theorem join_list_list (a b : PyType) : join (list a) (list b) = list (join a b) := by
  simp only [join]
@[joinLat] theorem join_set_set (a b : PyType) : join (set a) (set b) = set (join a b) := by
  simp only [join]
@[joinLat] theorem join_dict_dict (k₁ v₁ k₂ v₂ : PyType) :
    join (dict k₁ v₁) (dict k₂ v₂) = dict (join k₁ k₂) (join v₁ v₂) := by
  simp only [join]

section Dispatch

variable {n : Nat}
  (ih : ∀ a b c : PyType, sizeOf a + sizeOf b + sizeOf c ≤ n →
    join (join a b) c = join a (join b c))

include ih

/-- `P ⊔ (Q ⊔ x)` collapses when the outer pair is already incompatible. -/
theorem optWrap_assoc_any_right (P Q inner : PyType) (hpq : join P Q = any)
    (hsz : sizeOf P + sizeOf Q + sizeOf inner ≤ n) :
    optWrap (join P (join Q inner)) = any := by
  rw [← ih P Q inner hsz, hpq, join_any_left, optWrap_any]

/-- `(x ⊔ P) ⊔ Q` collapses when the inner pair is already incompatible. -/
theorem optWrap_assoc_any_left (inner P Q : PyType) (hpq : join P Q = any)
    (hsz : sizeOf inner + sizeOf P + sizeOf Q ≤ n) :
    optWrap (join (join inner P) Q) = any := by
  rw [ih inner P Q hsz, hpq, join_any_right, optWrap_any]

theorem optWrap_assoc_tuple_right (as bs : List PyType) (inner : PyType)
    (h : as.length = bs.length)
    (hsz : sizeOf (tuple as) + sizeOf (tuple bs) + sizeOf inner ≤ n) :
    optWrap (join (tuple (Z as bs)) inner)
      = optWrap (join (tuple as) (join (tuple bs) inner)) := by
  rw [← join_tuple_eq h]; exact congrArg optWrap (ih _ _ _ hsz)

theorem optWrap_assoc_tuple_left (inner : PyType) (as bs : List PyType)
    (h : as.length = bs.length)
    (hsz : sizeOf inner + sizeOf (tuple as) + sizeOf (tuple bs) ≤ n) :
    optWrap (join (join inner (tuple as)) (tuple bs))
      = optWrap (join inner (tuple (Z as bs))) := by
  rw [← join_tuple_eq h]; exact congrArg optWrap (ih _ _ _ hsz)

theorem optWrap_assoc_fn_right (as bs : List PyType) (r₁ r₂ inner : PyType)
    (h : as.length = bs.length)
    (hsz : sizeOf (fn as r₁) + sizeOf (fn bs r₂) + sizeOf inner ≤ n) :
    optWrap (join (fn (Z as bs) (join r₁ r₂)) inner)
      = optWrap (join (fn as r₁) (join (fn bs r₂) inner)) := by
  rw [← join_fn_eq h]; exact congrArg optWrap (ih _ _ _ hsz)

theorem optWrap_assoc_fn_left (inner : PyType) (as bs : List PyType) (r₁ r₂ : PyType)
    (h : as.length = bs.length)
    (hsz : sizeOf inner + sizeOf (fn as r₁) + sizeOf (fn bs r₂) ≤ n) :
    optWrap (join (join inner (fn as r₁)) (fn bs r₂))
      = optWrap (join inner (fn (Z as bs) (join r₁ r₂))) := by
  rw [← join_fn_eq h]; exact congrArg optWrap (ih _ _ _ hsz)

end Dispatch

-- Discharge an `ih` size premise from the (already `sizeOf_spec`-normalised) `hn`.
local macro "jsize" : tactic => `(tactic|
  (try simp only [opt.sizeOf_spec, list.sizeOf_spec, set.sizeOf_spec, dict.sizeOf_spec,
      tuple.sizeOf_spec, fn.sizeOf_spec, cls.sizeOf_spec] at *
   omega))

-- Prove an `as.length = bs.length` side condition from the ambient split hypothesis.
local macro "jlen" : tactic => `(tactic|
  (first
    | assumption
    | (simp_all only [beq_iff_eq, Nat.beq_eq]; done)
    | omega))

-- Prove `join P Q = any` for a pair of incompatible heads; the `cls`/`tuple`/`fn` pairs take
-- their disequality from the ambient split hypothesis.
local macro "jany" : tactic => `(tactic|
  (first
    | (simp only [join, beq, reduceCtorEq, reduceIte]; done)
    | (simp only [join, beq, reduceCtorEq]
       split_ifs <;> first | rfl | simp_all only [beq_iff_eq, reduceCtorEq])))

-- The deterministic replacement for `jsolve`'s `grind` fallback.
set_option hygiene false in
local macro "jfinish" : tactic => `(tactic|
  (first
    | rfl
    | (refine optWrap_assoc_any_left ih _ _ _ ?_ ?_ <;> [jany; jsize])
    | (refine Eq.symm (optWrap_assoc_any_left ih _ _ _ ?_ ?_) <;> [jany; jsize])
    | (refine optWrap_assoc_any_right ih _ _ _ ?_ ?_ <;> [jany; jsize])
    | (refine Eq.symm (optWrap_assoc_any_right ih _ _ _ ?_ ?_) <;> [jany; jsize])
    | (refine optWrap_assoc_tuple_left ih _ _ _ ?_ ?_ <;> [jlen; jsize])
    | (refine optWrap_assoc_tuple_right ih _ _ _ ?_ ?_ <;> [jlen; jsize])
    | (refine optWrap_assoc_fn_left ih _ _ _ _ _ ?_ ?_ <;> [jlen; jsize])
    | (refine optWrap_assoc_fn_right ih _ _ _ _ _ ?_ ?_ <;> [jlen; jsize])
    | ((first | rw [← join_list_list] | rw [← join_set_set] | rw [← join_dict_dict] | skip)
       refine congrArg optWrap (ih _ _ _ ?_)
       jsize)
    | (refine congrArg optWrap ?_
       rw [ih _ _ _ (by jsize)]
       congr 1
       first
         | rfl
         | (simp only [join, beq, reduceCtorEq]
            split_ifs <;> first | rfl | simp_all only [beq_iff_eq, reduceCtorEq]))
    | (refine congrArg optWrap ?_
       rw [← ih _ _ _ (by jsize)]
       congr 1
       first
         | rfl
         | (simp only [join, beq, reduceCtorEq]
            split_ifs <;> first | rfl | simp_all only [beq_iff_eq, reduceCtorEq]))
    | (simp_all only [beq_iff_eq, Bool.false_eq_true, not_true]; done)))


set_option hygiene false in
local macro "jsolve" : tactic => `(tactic|
  (try (simp only [opt.sizeOf_spec, list.sizeOf_spec, set.sizeOf_spec, dict.sizeOf_spec,
      tuple.sizeOf_spec, fn.sizeOf_spec, cls.sizeOf_spec] at *)
   repeat' (first
     | (simp (disch := omega) only [ih] at *)
     | (simp only [join, beq, reduceCtorEq, reduceIte, join_any_left, join_any_right,
          join_unknown_left, join_unknown_right,
          join_opt_int_right, join_opt_int_left, join_none_int,
          join_int_none, join_optWrap_int_right, join_optWrap_int_left,
          join_opt_bool_right, join_opt_bool_left, join_none_bool,
          join_bool_none, join_optWrap_bool_right, join_optWrap_bool_left,
          join_opt_str_right, join_opt_str_left, join_none_str,
          join_str_none, join_optWrap_str_right, join_optWrap_str_left,
          join_opt_float_right, join_opt_float_left, join_none_float,
          join_float_none, join_optWrap_float_right, join_optWrap_float_left,
          join_opt_list_right, join_opt_list_left, join_none_list,
          join_list_none, join_optWrap_list_right, join_optWrap_list_left,
          join_opt_set_right, join_opt_set_left, join_none_set,
          join_set_none, join_optWrap_set_right, join_optWrap_set_left,
          join_opt_tuple_right, join_opt_tuple_left, join_none_tuple,
          join_tuple_none, join_optWrap_tuple_right, join_optWrap_tuple_left,
          join_opt_dict_right, join_opt_dict_left, join_none_dict,
          join_dict_none, join_optWrap_dict_right, join_optWrap_dict_left,
          join_opt_cls_right, join_opt_cls_left, join_none_cls,
          join_cls_none, join_optWrap_cls_right, join_optWrap_cls_left,
          join_opt_fn_right, join_opt_fn_left, join_none_fn,
          join_fn_none, join_optWrap_fn_right, join_optWrap_fn_left,
          join_opt_opt, join_opt_none, join_none_opt,
          join_none_none, join_optWrap_optWrap, join_none_optWrap,
          join_optWrap_none, optWrap_any, join_opt_optWrap,
          join_optWrap_opt] at *)
     | split)
   all_goals (first
     | (simp_all only [join, beq, reduceCtorEq, reduceIte, join_any_left, join_any_right,
          join_unknown_left, join_unknown_right,
          join_opt_int_right, join_opt_int_left, join_none_int,
          join_int_none, join_optWrap_int_right, join_optWrap_int_left,
          join_opt_bool_right, join_opt_bool_left, join_none_bool,
          join_bool_none, join_optWrap_bool_right, join_optWrap_bool_left,
          join_opt_str_right, join_opt_str_left, join_none_str,
          join_str_none, join_optWrap_str_right, join_optWrap_str_left,
          join_opt_float_right, join_opt_float_left, join_none_float,
          join_float_none, join_optWrap_float_right, join_optWrap_float_left,
          join_opt_list_right, join_opt_list_left, join_none_list,
          join_list_none, join_optWrap_list_right, join_optWrap_list_left,
          join_opt_set_right, join_opt_set_left, join_none_set,
          join_set_none, join_optWrap_set_right, join_optWrap_set_left,
          join_opt_tuple_right, join_opt_tuple_left, join_none_tuple,
          join_tuple_none, join_optWrap_tuple_right, join_optWrap_tuple_left,
          join_opt_dict_right, join_opt_dict_left, join_none_dict,
          join_dict_none, join_optWrap_dict_right, join_optWrap_dict_left,
          join_opt_cls_right, join_opt_cls_left, join_none_cls,
          join_cls_none, join_optWrap_cls_right, join_optWrap_cls_left,
          join_opt_fn_right, join_opt_fn_left, join_none_fn,
          join_fn_none, join_optWrap_fn_right, join_optWrap_fn_left,
          join_opt_opt, join_opt_none, join_none_opt,
          join_none_none, join_optWrap_optWrap, join_none_optWrap,
          join_optWrap_none, optWrap_any, join_opt_optWrap,
          join_optWrap_opt]; done)
     | (try (simp (disch := omega) only [← ih] at *)
        simp_all only [join, beq, reduceCtorEq, reduceIte, join_any_left, join_any_right,
          join_unknown_left, join_unknown_right,
          join_opt_int_right, join_opt_int_left, join_none_int,
          join_int_none, join_optWrap_int_right, join_optWrap_int_left,
          join_opt_bool_right, join_opt_bool_left, join_none_bool,
          join_bool_none, join_optWrap_bool_right, join_optWrap_bool_left,
          join_opt_str_right, join_opt_str_left, join_none_str,
          join_str_none, join_optWrap_str_right, join_optWrap_str_left,
          join_opt_float_right, join_opt_float_left, join_none_float,
          join_float_none, join_optWrap_float_right, join_optWrap_float_left,
          join_opt_list_right, join_opt_list_left, join_none_list,
          join_list_none, join_optWrap_list_right, join_optWrap_list_left,
          join_opt_set_right, join_opt_set_left, join_none_set,
          join_set_none, join_optWrap_set_right, join_optWrap_set_left,
          join_opt_tuple_right, join_opt_tuple_left, join_none_tuple,
          join_tuple_none, join_optWrap_tuple_right, join_optWrap_tuple_left,
          join_opt_dict_right, join_opt_dict_left, join_none_dict,
          join_dict_none, join_optWrap_dict_right, join_optWrap_dict_left,
          join_opt_cls_right, join_opt_cls_left, join_none_cls,
          join_cls_none, join_optWrap_cls_right, join_optWrap_cls_left,
          join_opt_fn_right, join_opt_fn_left, join_none_fn,
          join_fn_none, join_optWrap_fn_right, join_optWrap_fn_left,
          join_opt_opt, join_opt_none, join_none_opt,
          join_none_none, join_optWrap_optWrap, join_none_optWrap,
          join_optWrap_none, optWrap_any, join_opt_optWrap,
          join_optWrap_opt]; done)
     | (refine congrArg optWrap (ih _ _ _ ?_)
        simp only [opt.sizeOf_spec, list.sizeOf_spec, set.sizeOf_spec, dict.sizeOf_spec,
          tuple.sizeOf_spec, fn.sizeOf_spec, cls.sizeOf_spec] at *
        omega)
     | jfinish)))

private theorem join_assoc_aux : ∀ (n : Nat) (a b c : PyType), sizeOf a + sizeOf b + sizeOf c ≤ n →
    join (join a b) c = join a (join b c) := by
  intro n
  induction n with
  | zero => intro a b c h; have := sizeOf_pos a; omega
  | succ n ih =>
    intro a b c hn
    cases a <;> cases b <;> cases c
    -- `tuple`/`fn` triples reassociate a length-indexed zip-map; handle them explicitly first.
    case tuple.tuple.tuple as bs cs =>
      by_cases hab : as.length = bs.length <;> by_cases hbc : bs.length = cs.length
      · rw [join_tuple_eq hab, join_tuple_eq hbc,
            join_tuple_eq (by rw [z_length]; omega), join_tuple_eq (by rw [z_length]; omega)]
        congr 1
        apply zip_map_assoc as bs cs hab hbc
        intro i h1 h2 h3
        refine ih as[i] bs[i] cs[i] ?_
        have := List.sizeOf_lt_of_mem (List.getElem_mem (l := as) h1)
        have := List.sizeOf_lt_of_mem (List.getElem_mem (l := bs) h2)
        have := List.sizeOf_lt_of_mem (List.getElem_mem (l := cs) h3)
        simp only [PyType.tuple.sizeOf_spec] at hn; omega
      · rw [join_tuple_eq hab, join_tuple_ne hbc, join_tuple_ne (by rw [z_length]; omega), join_any_right]
      · rw [join_tuple_ne hab, join_any_left, join_tuple_eq hbc, join_tuple_ne (by rw [z_length]; omega)]
      · rw [join_tuple_ne hab, join_any_left, join_tuple_ne hbc, join_any_right]
    case fn.fn.fn as r1 bs r2 cs r3 =>
      by_cases hab : as.length = bs.length <;> by_cases hbc : bs.length = cs.length
      · rw [join_fn_eq hab, join_fn_eq hbc,
            join_fn_eq (by rw [z_length]; omega), join_fn_eq (by rw [z_length]; omega)]
        congr 1
        · apply zip_map_assoc as bs cs hab hbc
          intro i h1 h2 h3
          refine ih as[i] bs[i] cs[i] ?_
          have := List.sizeOf_lt_of_mem (List.getElem_mem (l := as) h1)
          have := List.sizeOf_lt_of_mem (List.getElem_mem (l := bs) h2)
          have := List.sizeOf_lt_of_mem (List.getElem_mem (l := cs) h3)
          simp only [PyType.fn.sizeOf_spec] at hn; omega
        · refine ih r1 r2 r3 ?_
          simp only [PyType.fn.sizeOf_spec] at hn; omega
      · rw [join_fn_eq hab, join_fn_ne hbc, join_fn_ne (by rw [z_length]; omega), join_any_right]
      · rw [join_fn_ne hab, join_any_left, join_fn_eq hbc, join_fn_ne (by rw [z_length]; omega)]
      · rw [join_fn_ne hab, join_any_left, join_fn_ne hbc, join_any_right]
    all_goals
      first
      | (simp only [joinPlain, joinLat]; done)
      | (simp only [join, beq, reduceCtorEq, ite_true, ite_false,
            join_any_left, join_any_right, join_unknown_left, join_unknown_right]; done)
      | (simp only [join, beq, reduceIte, reduceCtorEq]; split_ifs <;> simp_all; done)
      | jsolve

--------------------------------------- LANDMARK ---------------------------------------
/-- **Associativity** of the lattice join, on the full lattice: `(a ⊔ b) ⊔ c = a ⊔ (b ⊔ c)`. -/
theorem join_assoc (a b c : PyType) : join (join a b) c = join a (join b c) :=
  join_assoc_aux (sizeOf a + sizeOf b + sizeOf c) a b c (Nat.le_refl _)
--------------------------------------- LANDMARK ---------------------------------------

end TypeInfer.PyType
