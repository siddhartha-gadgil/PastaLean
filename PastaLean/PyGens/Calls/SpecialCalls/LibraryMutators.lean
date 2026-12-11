import PastaLean.PyGens.Calls.CallEffects
import PastaLean.PyGens.Calls.CallShared
import PastaLean.PyGens.Core.Assign

open Lean Meta Elab Term Qq Std

namespace PastaLean

/-- Lower a library mutator used AS A STATEMENT (`heapq.heappush(h, x)`, `heapify(h)`, or a discarded
`heappop(h)`) to a rebuild of each argument it declares it mutates — `h := stmtFn h …`. The spec
comes from `Libraries` (`libraryMutatorOf?`), so no library names appear here. A mutated argument
may be a plain variable, a subscript (`heappush(d[v], x)` → rebuild `d`), or an attribute
(`heappush(self.small, x)` → record update).

`none` means "this call is not a library mutator at all", and only that: the generic call path then
handles it. Once the callee IS one, every failure below is an ERROR rather than a fall-through,
because the generic path emits `let _ := f x …` and would silently discard the mutation. -/
def lowerLibraryMutatorDoElem? (funcJson : Json) (argsArray : Array Json) (argsCodes : Array (TSyntax `term))
    (_kw : PyKeywordArgs) : PygenM (Option (TSyntax `doElem)) := do
  let some spec := libraryMutatorOf? funcJson | return none
  let member := (funcJson.getObjValAs? String "library_member").toOption.getD spec.stmtFn.toString
  -- Store the rebuilt value back into the argument at `idx`, whatever lvalue it is.
  let storeBack (idx : Nat) (newVal : TSyntax `term) : PygenM (TSyntax `doElem) := do
    let some arg := argsArray[idx]? |
      throwError s!"{member}() mutates argument {idx}, but was called with {argsArray.size} \
        argument(s)."
    let unsupported : PygenM (TSyntax `doElem) :=
      throwError s!"{member}() mutates its argument in place, which needs an assignable target; \
        argument {idx} is not one."
    match jsonNodeType? arg with
    | some "Name" =>
        let hIdent ← getCode arg `ident
        `(doElem| $hIdent:ident := $newVal)
    | some "Subscript" =>
        match ← nestedSubscriptSetDoElem? arg newVal with
        | some elem => pure elem
        | none => unsupported
    | some "Attribute" =>
        if (selfAttrTarget? arg).isSome && (← hasVar `self) then
          selfRecordUpdateDoElem (selfAttrTarget? arg).get! newVal
        else
          let .ok recv := arg.getObjVal? "value" | unsupported
          let .ok attr := arg.getObjValAs? String "attr" | unsupported
          attrRecordUpdateDoElem recv attr newVal (arg.getObjValAs? Bool "_unwrap_opt" == .ok true)
    | _ => unsupported
  let fn := mkIdent spec.stmtFn
  -- The rebuilt value reads the ORIGINAL arguments, then each mutated slot is reassigned. One
  -- mutated slot takes the whole result (`.2` when the mutator is `paired`); several take it
  -- apart, `stmtFn` returning them as a right-nested tuple in `mutates` order.
  let call ← `($fn $argsCodes*)
  let mut elems : Array (TSyntax `doElem) := #[]
  for k in [0 : spec.mutates.length] do
    let idx := spec.mutates[k]!
    let newVal ←
      if spec.mutates.length == 1 then
        (if spec.paired then `(($call).2) else pure call)
      else
        -- `.2.2.….1`, with the last slot taking the tail whole.
        let mut t := call
        for _ in [0 : k] do t ← `(($t).2)
        if k + 1 == spec.mutates.length then pure t else `(($t).1)
    elems := elems.push (← storeBack idx newVal)
  if elems.isEmpty then
    throwError s!"{member}() declares a mutator with no mutated argument."
  if h : elems.size = 1 then return some elems[0]
  return some ⟨mkNullNode (elems.map TSyntax.raw)⟩

end PastaLean
