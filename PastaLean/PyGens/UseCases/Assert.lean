import PastaLean.PyGens.Basic
import PastaLean.PyGens.Core.Utils
import PastaLean.PyGens.Calls.CallEffects
import PastaLean.PyVerify.AssertTactic

open Lean Meta Elab Term Qq Std

namespace PastaLean

/-- The test of an `assert` in the run twin, as a `Bool`. A test that carries an effect (a call to a
function that raises, `input()`) is awaited in place, the way an `if` test is. -/
def assertConditionTerm (testJson : Json) : PygenM (TSyntax `term) := do
  if jsonUsesMonadicEffect testJson then
    truthyConditionTerm testJson (← inlineEffectfulTerm testJson)
  else
    truthyConditionTerm testJson (← withPropCondition false (getCode testJson `term))

/-- The message of the `AssertionError` of a failing `assert`: `str(msg)`, or `""` without one. -/
def assertMessageTerm (json : Json) : PygenM (TSyntax `term) := do
  match jsonFieldOption json "msg" with
  | some msgJson =>
      let msgCode ← getCode msgJson `term
      `($(mkIdent ``PastaLean.pyStr) $msgCode)
  | none => `("")

/-- What a failing `assert` evaluates to where no handler can observe it: the default of the result
type, after logging the error kind (`pyPanic` splits the kind off at the first colon). -/
def assertPanicTerm (json : Json) : PygenM (TSyntax `term) := do
  let panicIdent := mkIdent ``PastaLean.pyPanic
  match jsonFieldOption json "msg" with
  | some _ =>
      let msgTerm ← assertMessageTerm json
      `($panicIdent ("AssertionError: " ++ $msgTerm))
  | none => `($panicIdent "AssertionError")

@[pygen "Assert"]
def assertSyntax : (kind : SyntaxNodeKind) → Json →
    PygenM (TSyntax kind)
    | `doElem, json => do
        let .ok testJson := json.getObjValAs? Json "test" |
          throwError
          s!"Assert node does not have a 'test' field or it is not a JSON value: {json}"
        -- The runnable `'rn` / `--mode run` (approx) twin is what executes, so a failing `assert` must
        -- take effect there; the prove (exact) version keeps the obligation below.
        if (← getNumericMode) == .approx then
          let condTerm ← assertConditionTerm testJson
          -- An assert the driver marked `_raising_op` sits where a handler can observe it: it throws
          -- `AssertionError`. Any other failing assert returns the default of the result type after
          -- logging the kind, like a total runtime operation. The early `return` makes the check
          -- control flow, so a pure check cannot be erased as dead code.
          if isRaisingOpJson json then
            let msgTerm ← assertMessageTerm json
            let excTerm ← `($(mkIdent ``PastaLean.PyException.Raise) "AssertionError" $msgTerm)
            return ← `(doElem| if $condTerm then pure () else throw $excTerm)
          let panicTerm ← assertPanicTerm json
          return ← `(doElem| if $condTerm then pure () else return $panicTerm)
        let testTerm ← withPropCondition true (getCode testJson `term)
        let hName := mkIdent (← freshName `ht)
        `(doElem | have $hName : $testTerm := by
            taste?
         )
    | `command, json => do
        -- A top-level `assert` (outside any function) has no `do` block to host a `have`, so emit a
        -- top-level `theorem` instead (prove version only — the run twin drops it). Proved by
        -- `taste?`, else left as `sorry`. Same `(test = true)` shape as the inline case.
        if (← getNumericMode) == .approx then
          return ⟨mkNullNode #[]⟩
        let .ok testJson := json.getObjValAs? Json "test" |
          throwError
          s!"Assert node does not have a 'test' field or it is not a JSON value: {json}"
        let testTerm ← withPropCondition true (getCode testJson `term)
        let hName := mkIdent (← freshName `assert_stmt)
        -- `@[taste_ingr]` adds the proved theorem to the simp set + best-effort grind, so later
        -- `taste?`s reuse it (leaf-first composition).
        `(command| @[taste_ingr] theorem $hName : $testTerm := by
            taste?
          )
    | _, _ => throwError s!"Unsupported syntax category for Assert node"

/-- Term-position `assert`, used by the *pure* (non-monadic) body path: an `assert` followed by the
rest of the body lowers to `have ht : … := by taste?; <rest>`, exactly the way `Head_Assign` threads
`let x := v; <rest>`. This is what keeps an assert-bearing function NON-monadic (no `Id.run do`) when
its other statements are pure — only the absence of this generator previously forced the monadic
fallback. The run twin (approx) tests the condition instead: the rest when it holds, else the default
of the result type after logging `AssertionError` (see `assertSyntax`). -/
@[pygen "Head_Assert"]
def assertHeadSyntax : (kind : SyntaxNodeKind) → Json →
    PygenM (TSyntax kind)
    | `term, json => do
        let .ok rest := json.getObjValAs? (List Json) "rest" | throwError
          s!"Assert node does not have a 'rest' field or it is not a JSON value: {json}"
        let .ok testJson := json.getObjValAs? Json "test" | throwError
          s!"Assert node does not have a 'test' field or it is not a JSON value: {json}"
        if (← getNumericMode) == .approx then
          let condTerm ← assertConditionTerm testJson
          let tailCode ← if rest.isEmpty then `(()) else withoutCheck do getCode (← splitList rest) `term
          let panicTerm ← assertPanicTerm json
          return ← `(if $condTerm then $tailCode else $panicTerm)
        -- Allocate this assert's `ht` name BEFORE lowering the rest, so the names ascend in body
        -- order (`ht_1; ht_2; …`); lowering the rest first would number them in reverse.
        let hName := mkIdent (← freshName `ht)
        let testTerm ← withPropCondition true (getCode testJson `term)
        let tailCode ← if rest.isEmpty then `(()) else withoutCheck do getCode (← splitList rest) `term
        `(have $hName : $testTerm := by taste?
          $tailCode)
    | _, _ => throwError s!"Unsupported syntax category for Head_Assert node"


end PastaLean
