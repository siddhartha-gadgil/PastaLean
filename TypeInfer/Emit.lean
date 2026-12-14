import TypeInfer.PyType

/-!
# `PyType` → Lean type syntax

`toTypeSyntax?` turns a known `PyType` into the Lean type the runtime uses for it, and returns
`none` for anything still `unknown`/`any` — the caller then leaves the binder untyped (today) or
boxes it as `PyAny`.

`float` has no fixed answer: it is `ℚ` in exact mode, `ℝ` in a real-marked context and `Float`
under `--approx`. The caller resolves that and passes the type in as `floatTy`.
-/

namespace TypeInfer

open Lean

/-- The Lean type for a `PyType`; `none` if the type is not fully known.

`floatTy` is the caller's choice of `ℚ` / `ℝ` / `Float` for Python's `float`. -/
partial def toTypeSyntax? [Monad m] [MonadQuotation m]
    (floatTy : TSyntax `term) (anyTy : TSyntax `term) :
    PyType → m (Option (TSyntax `term))
  -- `unknown` is "no information yet" → no ascription (let Lean infer). `any` is the *known*-dynamic
  -- top type → the runtime `PyAny`, so a genuinely heterogeneous container (`list[any]` → `List PyAny`)
  -- materialises as a total, running fallback instead of leaving Lean's instance search stuck.
  | .unknown => return none
  | .any => return some anyTy
  | .int => return some (mkIdent ``Int)
  | .bool => return some (mkIdent ``Bool)
  | .str => return some (mkIdent ``String)
  | .float => return some floatTy
  | .none => return some (mkIdent ``Unit)
  | .cls n => return some (mkIdent n.toName)
  | .list e => do
      let some elem ← toTypeSyntax? floatTy anyTy e | return none
      return some (← `(List $elem))
  -- Sets are an insertion-ordered list + hash index (`PyAPI/Sets.lean`): O(1) membership.
  | .set e => do
      let some elem ← toTypeSyntax? floatTy anyTy e | return none
      return some (← `(PastaLean.PySet $elem))
  | .opt e => do
      let some inner ← toTypeSyntax? floatTy anyTy e | return none
      return some (← `(Option $inner))
  -- Dicts keep insertion order: a key array + hash map (`PyAPI/PyDict.lean`), as sets do above.
  | .dict k v => do
      let some key ← toTypeSyntax? floatTy anyTy k | return none
      let some val ← toTypeSyntax? floatTy anyTy v | return none
      return some (← `(PastaLean.PyDict $key $val))
  | .tuple es => do
      let mut parts := #[]
      for e in es do
        let some part ← toTypeSyntax? floatTy anyTy e | return none
        parts := parts.push part
      -- `tuple[]` has no Lean counterpart; a one-element tuple is the one-item list its display lowers
      -- to. Right-nest to match Lean's right-associative `×` and the value `(a, b, c)` = `(a, (b, c))`
      -- the codegen emits. A left-nested `((a × b) × c)` would not unify with that value.
      match parts.toList with
      | [] => return none
      | [only] => return some (← `(List $only))
      | ps =>
          let init := ps.getLast!
          return some (← ps.dropLast.foldrM (fun p acc => `($p × $acc)) init)
  -- `Callable[[A, B], R]` → `A → B → R`. A nullary `Callable[[], R]` is a `fun () ↦ …` thunk in the
  -- codegen, i.e. `Unit → R` — not bare `R` (which the empty loop would leave).
  | .fn as r => do
      let some ret ← toTypeSyntax? floatTy anyTy r | return none
      if as.isEmpty then return some (← `(Unit → $ret))
      let mut ty := ret
      for a in as.reverse do
        let some aTy ← toTypeSyntax? floatTy anyTy a | return none
        ty ← `($aTy → $ty)
      return some ty

end TypeInfer
