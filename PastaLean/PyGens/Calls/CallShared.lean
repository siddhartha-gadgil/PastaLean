import PastaLean.Imports
import PastaLean.Codegen
import PastaLean.PyGens.Basic
import PastaLean.PyGens.Core.Utils
import TypeInfer

open Lean Meta Elab Term Qq Std

namespace PastaLean

/-- Keyword-argument object in Python call JSON. -/
abbrev PyKeywordArgs := Std.TreeMap.Raw String Json compare

/-- The Lean type of a `PyType`, with `float` resolved against the current numeric mode. -/
def pyTypeSyntax? (t : TypeInfer.PyType) : PygenM (Option (TSyntax `term)) := do
  let floatTy : TSyntax `term ← match ← getNumericMode with
    | .exact => pure (mkIdent (if (← getRealContext) then ``Real else ``Rat))
    | .approx => pure (mkIdent ``Float)
  -- `--generic-element`: a library module's dynamic top type becomes its bound element type.
  let anyTy : TSyntax `term := match ← getGenericElem with
    | some n => ⟨mkIdent n.toName⟩
    | none => ⟨mkIdent `PyAny⟩
  TypeInfer.toTypeSyntax? floatTy anyTy t

/-- Split a `defaultdict[k, v]` annotation node into its key and value annotations. -/
def defaultDictAnnParts? (ann : Json) : Option (Json × Json) :=
  if jsonNodeType? ann != some "Subscript" then none
  else match (ann.getObjVal? "value").toOption, (ann.getObjVal? "slice").toOption with
    | some value, some slice =>
        if value.getObjValAs? String "id" != .ok "defaultdict" then none
        else if jsonNodeType? slice != some "Tuple" then none
        else
          let elts := (slice.getObjValAs? (Array Json) "elts").toOption.getD #[]
          match elts[0]?, elts[1]? with
          | some k, some v => some (k, v)
          | _, _ => none
    | _, _ => none

/-- Like `pyTypeSyntax?` but run-suffixes user-class names (`ListNode` → `ListNode'rn` in the run
twin) — `TypeInfer`'s emitter is context-free, so a class inside a `_ty` (`Option ListNode`,
`List TreeNode`) would otherwise stay unsuffixed and clash with the suffixed struct. -/
partial def runAwareTypeSyntax? (t : TypeInfer.PyType) : PygenM (Option (TSyntax `term)) := do
  match t with
  | .cls c => return some (mkIdent (← suffixIfUserName c).toName)
  | .opt e => match ← runAwareTypeSyntax? e with | some s => return some (← `(Option $s)) | none => return none
  | .list e => match ← runAwareTypeSyntax? e with | some s => return some (← `(List $s)) | none => return none
  | .set e => match ← runAwareTypeSyntax? e with | some s => return some (← `(PastaLean.PySet $s)) | none => return none
  | other => pyTypeSyntax? other

/-- Emit a type from an annotation, honouring the `_seq: "array"` marker the eligibility pass stamps
on each `list[...]` level: an `array_ok` list becomes `Array` (recursively, so `list[list[int]]` →
`Array (Array Int)`) in the runnable twin. The marker has no `PyType` slot, so `pyTypeSyntax? ∘
ofAnnotation` would drop it — hence this reads it off the annotation directly, falling back to the
`PyType` path for un-marked (or non-`list`) levels. -/
partial def seqAwareTypeSyntax? (ann : Json) : PygenM (Option (TSyntax `term)) := do
  let isArrList := (ann.getObjValAs? String "node_type" == .ok "Subscript")
    && ((ann.getObjVal? "value").toOption.any (·.getObjValAs? String "id" |>.toOption |>.any (· == "list")))
    && (ann.getObjValAs? String "_seq" == .ok "array")
  if isArrList && (← getNumericMode) == .approx then
    match ann.getObjVal? "slice" with
    | .ok elemAnn =>
        match ← seqAwareTypeSyntax? elemAnn with
        | some et => return some (← `(Array $et))
        | none => runAwareTypeSyntax? (TypeInfer.ofAnnotation ann)
    | _ => runAwareTypeSyntax? (TypeInfer.ofAnnotation ann)
  else runAwareTypeSyntax? (TypeInfer.ofAnnotation ann)

/-- The Lean type stamped on a node by the inference pass (`_ty`), if any. `_ty` is an annotation
node, so it round-trips through `PyType` and the full emitter — covering lists, dicts, tuples and
`Optional`, not just the shapes the annotation reader handles directly. -/
def stampedTypeSyntax? (node : Json) : PygenM (Option (TSyntax `term)) := do
  match jsonFieldOption node "_ty" with
  | some ann =>
      -- `defaultdict[k, v]` is backed by `PyDefaultDict`; `PyType` models it as a plain dict, so
      -- round-tripping it through the emitter would wrongly yield `PyDict`.
      match defaultDictAnnParts? ann with
      | some (k, v) =>
          match ← pyTypeSyntax? (TypeInfer.ofAnnotation k), ← pyTypeSyntax? (TypeInfer.ofAnnotation v) with
          | some kt, some vt => return some (← `(Libraries.collections.PyDefaultDict $kt $vt))
          | _, _ => return none
      | none => seqAwareTypeSyntax? ann
  | none => return none

/-- Did TypeInfer find that every `return` of the function produces its declared `dict[K, Any]` (`_any_dict_return` on
the `returns` annotation)? Only then is that type the codomain, and returned displays are lowered against it. -/
def returnFitsAnyDict (ann : Json) : Bool :=
  ann.getObjValAs? Bool "_any_dict_return" == .ok true

/-- Is `target` ascribed with its declared type `ty`: does its `_ty` stamp read back as `ty`? A value lowered against `ty`
then has the binding's own type. Both sides go through the annotation form, which spells `Any` as `PyAny`. -/
def ascribedAsDeclared (target : Json) (ty : TypeInfer.PyType) : Bool :=
  match jsonFieldOption target "_ty", TypeInfer.toAnnotation? ty with
  | some stamped, some declared => TypeInfer.ofAnnotation stamped == TypeInfer.ofAnnotation declared
  | _, _ => false

/-- Infer a simple runtime type from a value expression when the shape is obvious. -/
def inferSimpleValueTypeSyntax? (json : Json) : PygenM (Option (TSyntax `term)) :=
  pyTypeSyntax? (TypeInfer.ofValue json)

/-- Infer a simple iterable element type from obvious literal iterables. -/
def inferIterableElemTypeSyntax? (json : Json) : PygenM (Option (TSyntax `term)) := do
  -- Iterating a `String` yields `Char`, not a one-character `String`.
  match TypeInfer.ofValue json with
  | .str => return some (mkIdent ``Char)
  | t => pyTypeSyntax? t.elemType

/-- `match v with | (x₀, …, xₙ) => (box x₀, …)`, boxing the components typed `Any`. -/
partial def boxTupleParts (v : TSyntax `term) (ts : List TypeInfer.PyType) : PygenM (TSyntax `term) := do
  if ts.length < 2 then return v
  let xs ← ts.mapM fun _ => do return mkIdent (← freshName `p'_part)
  let parts ← (xs.zip ts).mapM fun (x, t) => match t with
    | .any => `(($x : PastaLean.PyAny))
    | .tuple us => boxTupleParts x us
    | _ => pure x
  let pat ← xs.dropLast.foldrM (fun x acc => `(($x, $acc))) (xs.getLast! : TSyntax `term)
  let body ← parts.dropLast.foldrM (fun p acc => `(($p, $acc))) parts.getLast!
  `(match $v:term with | $pat => $body)

/-- Lower `value` against its declared type `ty`, boxing the parts typed `Any` (a tuple literal is
matched componentwise), so `return None, i` in a `-> tuple[Any, int]` function yields `(PyAny.none, i)`. -/
partial def lowerAgainstType (lower : Json → PygenM (TSyntax `term)) (value : Json) :
    TypeInfer.PyType → PygenM (TSyntax `term)
  | .any => do
      match jsonNodeType? value with
      -- A literal in an `Any` slot is a boxed, insertion-ordered container, not a `PyDict`/`List`.
      | some "Dict" =>
          let entries := (value.getObjValAs? (Array Json) "entries").toOption.getD #[]
          let pairOf (entryJson : Json) : PygenM (TSyntax `term) := do
            let .ok keyJson := entryJson.getObjValAs? Json "key" | throwError
              s!"Dict entry is missing a 'key' field: {entryJson}"
            let .ok valueJson := entryJson.getObjValAs? Json "value" | throwError
              s!"Dict entry is missing a 'value' field: {entryJson}"
            `(($(← lowerAgainstType lower keyJson .any), $(← lowerAgainstType lower valueJson .any)))
          if entries.any (·.getObjVal? "spread" |>.toOption.isSome) then
            -- A spread of a typed dict (a `PyDict`) boxes in insertion order.
            let chunks ← entries.mapM fun entryJson => do
              match entryJson.getObjVal? "spread" with
              | .ok spreadJson =>
                  `(PastaLean.PyAny.pairsOf $(← lowerAgainstType lower spreadJson .any))
              | _ => `([$(← pairOf entryJson)])
            match chunks.toList with
            | [] => `(PastaLean.PyAny.dict [])
            | first :: rest =>
                let joined ← rest.foldlM (fun acc chunk => `($acc ++ $chunk)) first
                `(PastaLean.PyAny.dictOfPairs $joined)
          else
            let kvs ← entries.mapM pairOf
            `(PastaLean.PyAny.dictOfPairs [$kvs,*])
      | some "List" =>
          let es := (value.getObjValAs? (Array Json) "elts").toOption.getD #[]
          let xs ← es.mapM fun e => lowerAgainstType lower e .any
          `(PastaLean.PyAny.list [$xs,*])
      | _ =>
          let v ← withBoxReturnContext true (lower value)
          `(($v : PastaLean.PyAny))
  | .tuple ts => do
      let elts := (value.getObjValAs? (Array Json) "elts").toOption.getD #[]
      if jsonNodeType? value != some "Tuple" || elts.size != ts.length || elts.size < 2
          || !ts.any TypeInfer.PyType.boxesAny then
        if ts.any TypeInfer.PyType.boxesAny then
          -- A non-literal tuple (`return scanstring(s, i)`) is destructured and its `Any` parts boxed.
          return ← boxTupleParts (← lower value) ts
        return ← lower value
      let parts ← (elts.toList.zip ts).mapM fun (e, t) => lowerAgainstType lower e t
      let init := parts.getLast!
      parts.dropLast.foldrM (fun p acc => `(($p, $acc))) init
  | .list .any => do
      if jsonNodeType? value != some "List" then return ← lower value
      let es := (value.getObjValAs? (Array Json) "elts").toOption.getD #[]
      let xs ← es.mapM fun e => lowerAgainstType lower e .any
      `(([$xs,*] : List PastaLean.PyAny))
  -- A list whose element has a dynamic part (`list[tuple[str, Any]]`): lower each element against it. Not
  -- under `--heap`, where a list display is allocated by `listSyntax`.
  | .list e => do
      if !e.boxesAny || jsonNodeType? value != some "List" || (← getHeapMode) then return ← lower value
      let es := (value.getObjValAs? (Array Json) "elts").toOption.getD #[]
      let xs ← es.mapM fun elt => lowerAgainstType lower elt e
      match ← runAwareTypeSyntax? e with
      | some et => `(([$xs,*] : List $et))
      | none => `([$xs,*])
  -- A dict display with `Any` values: box each value (a `None` becomes `PyAny.none`) and ascribe
  -- `PyDict K PyAny`, the type a `dict[K, Any]` annotation emits. An `Any` key, or `--heap`, keeps the
  -- plain lowering.
  | .dict k .any => do
      if jsonNodeType? value != some "Dict" || k == .any || (← getHeapMode) then return ← lower value
      let entries := (value.getObjValAs? (Array Json) "entries").toOption.getD #[]
      let dictTerm ← dictOfListTerm entries lower fun v => lowerAgainstType lower v .any
      match ← pyTypeSyntax? k with
      | some kTy => `(($dictTerm : PastaLean.PyDict $kTy PastaLean.PyAny))
      | none => pure dictTerm
  -- `Optional[T]` where `T` has a dynamic part: a display is lowered against `T`, and the codomain's `some`
  -- coercion wraps it. `None` and any other value (a name, a call) keep the plain lowering.
  | .opt e => do
      match jsonNodeType? value with
      | some "Dict" | some "List" | some "Tuple" =>
          if e != .any && e.boxesAny then lowerAgainstType lower value e else lower value
      | _ => lower value
  | _ => lower value

/-- Read the positional parameter names from a lambda node without depending on `FuncDef.lean`. -/
def lambdaArgIdents (json : Json) : PygenM (Array (TSyntax `ident)) := do
  let .ok argsJson := json.getObjValAs? Json "args" | throwError
    s!"Lambda node does not have an 'args' field or it is not a JSON value: {json}"
  let .ok argsArray := argsJson.getObjValAs? (Array Json) "args" | throwError
    s!"Lambda args does not have an 'args' field or it is not a JSON array: {argsJson}"
  argsArray.mapM fun argJson => do
    let .ok argName := argJson.getObjValAs? String "arg" | throwError
      s!"Lambda argument does not have an 'arg' field or it is not a string: {argJson}"
    pure (mkIdent argName.toName)

/--
Stamp a binary lambda with either concrete runtime types or `_` placeholders so overloaded
operators inside higher-order calls elaborate more predictably.
-/
def typedBinaryLambdaCode (funcJson : Json) (fallback : TSyntax `term)
    (paramTy? : Option (TSyntax `term)) : PygenM (TSyntax `term) := do
  unless funcJson.getObjValAs? String "node_type" == .ok "Lambda" do
    return fallback
  let argIdents ← lambdaArgIdents funcJson
  unless argIdents.size == 2 do
    return fallback
  let .ok bodyJson := funcJson.getObjValAs? Json "body" | throwError
    s!"Lambda node does not have a 'body' field or it is not a JSON value: {funcJson}"
  let bodyStx ← getCode bodyJson `term
  let arg0 := argIdents[0]!
  let arg1 := argIdents[1]!
  let paramTy ← match paramTy? with
    | some stx => pure stx
    | none => `(_)
  `(fun ($arg0 : $paramTy) ↦ fun ($arg1 : $paramTy) ↦ $bodyStx)

/-- A value-and-mutate method resolved for its actual arguments: the `(value, rest)` runtime pair plus
how many leading args each side consumes (`valueArgc`, `restArgc`). `pop` is index-based on a
list/set (0-1 args) but key-based on a dict (`pop(key, default)`, 2 args); a 2-arg pop is
unambiguously the dict form, whose `rest` drops the default and keeps only the key. A `None` default
reads `d.get(key)`, an `Option`, so the value side takes the key only too. -/
def valueAndMutateMethod? (attr : String) (args : Array Json) :
    Option (Lean.Name × Lean.Name × Nat × Nat) :=
  let argc := args.size
  match attr with
  | "pop"     =>
      if argc == 2 then
        if isNoneConstantJson args[1]! then
          some (``PastaLean.pyGetOpt?, ``PastaLean.pyDictPopRest, 1, 1)
        else some (``PastaLean.pyDictPopValue, ``PastaLean.pyDictPopRest, 2, 1)
      else if argc ≤ 1 then some (``PastaLean.pyPopValue, ``PastaLean.pyPopRest, argc, argc)
      else none
  | "popleft" =>
      if argc == 0 then some (``PastaLean.pyPopLeftValue, ``PastaLean.pyPopLeftRest, 0, 0) else none
  | "popitem" =>
      if argc == 0 then some (``PastaLean.pyPopItemValue, ``PastaLean.pyPopItemRest, 0, 0) else none
  -- `d.setdefault(key, default)`: value is `d[key]`-or-default (`pyGetD`), rest inserts when absent.
  | "setdefault" =>
      if argc == 2 then some (``PastaLean.pyGetD, ``PastaLean.pyDictSetdefaultRest, 2, 2) else none
  | _         => none

/-- Swap the `(value, rest)` pop pair to its O(1) `Array` variant when the receiver is `array_ok`
(the substitution table, `PastaLean/PyVerify/Twin/Table.lean`). -/
def arrayPopFns (valueFn restFn : Lean.Name) : Lean.Name × Lean.Name :=
  (Twin.runPrim valueFn, Twin.runPrim restFn)

/-- The runtime pair for `recv.<attr>(args)` and how many leading args each side takes:
`(value fn, rest fn, value argc, rest argc)`. An `array_ok` receiver in approx mode keeps the `Array`
twin pair. Any other one-argument `pop` goes through `PyPopOne*`, which reads the receiver's type to
tell a list index from a dict key (`xs.pop(i)` and `d.pop(k)` share the name). -/
def popFnsFor? (attr : String) (args : Array Json) (seqIsArray : Bool) :
    PygenM (Option (Lean.Name × Lean.Name × Nat × Nat)) := do
  let some (valueFn, restFn, valueArgc, restArgc) := valueAndMutateMethod? attr args | return none
  if seqIsArray && (← getNumericMode) == .approx then
    let (vf, rf) := arrayPopFns valueFn restFn
    return some (vf, rf, valueArgc, restArgc)
  if attr == "pop" && args.size == 1 && !seqIsArray then
    return some (``PastaLean.pyPopOneValue, ``PastaLean.pyPopOneRest, 1, 1)
  return some (valueFn, restFn, valueArgc, restArgc)

/-- Recognize `container.<m>(args…)` for a value-and-mutate method `m` on an already-declared
mutable variable. Returns the runtime pair, the receiver, the value-form args, and the rest-form
args (each a prefix of the call's args). A freshly-seen receiver is not a mutation site, so it
returns `none`. -/
def popCallParts? (value : Json) :
    PygenM (Option ((Lean.Name × Lean.Name) × TSyntax `ident × Array (TSyntax `term) × Array (TSyntax `term))) := do
  unless jsonNodeType? value == some "Call" do return none
  let .ok funcJson := value.getObjVal? "func" | return none
  unless jsonNodeType? funcJson == some "Attribute" do return none
  let .ok attr := funcJson.getObjValAs? String "attr" | return none
  let args := (value.getObjValAs? (Array Json) "args").toOption.getD #[]
  let some (valueFn, restFn, valueArgc, restArgc) ←
    popFnsFor? attr args (value.getObjValAs? String "_seq" == .ok "array") | return none
  let .ok receiverJson := funcJson.getObjVal? "value" | return none
  unless jsonNodeType? receiverJson == some "Name" do return none
  let receiverIdent ← getCode receiverJson `ident
  unless (← hasVar receiverIdent.getId) do return none
  let argCodes ← args.mapM (getCode · `term)
  return some ((valueFn, restFn), receiverIdent, argCodes.extract 0 valueArgc, argCodes.extract 0 restArgc)

/-- Like `popCallParts?` but for a receiver that is a single-level subscript on a mutable Name
(`d[c].popleft()`, `g[f].pop()`): returns the runtime pair, the base container ident, the index
term, and the value/rest args. The update must rebuild `base[idx]` via `pySetItem`, not reassign a
plain ident. -/
def popCallSubscriptParts? (value : Json) :
    PygenM (Option ((Lean.Name × Lean.Name) × TSyntax `ident × TSyntax `term × Array (TSyntax `term) × Array (TSyntax `term))) := do
  unless jsonNodeType? value == some "Call" do return none
  let .ok funcJson := value.getObjVal? "func" | return none
  unless jsonNodeType? funcJson == some "Attribute" do return none
  let .ok attr := funcJson.getObjValAs? String "attr" | return none
  let args := (value.getObjValAs? (Array Json) "args").toOption.getD #[]
  let some (valueFn, restFn, valueArgc, restArgc) ← popFnsFor? attr args false | return none
  let .ok receiverJson := funcJson.getObjVal? "value" | return none
  unless jsonNodeType? receiverJson == some "Subscript" do return none
  let .ok baseJson := receiverJson.getObjVal? "value" | return none
  let .ok sliceJson := receiverJson.getObjVal? "slice" | return none
  -- Only a plain `base[idx]` with `base` a mutable Name (not a slice, not a nested subscript).
  unless jsonNodeType? baseJson == some "Name" do return none
  if jsonNodeType? sliceJson == some "Slice" then return none
  let baseIdent ← getCode baseJson `ident
  unless (← hasVar baseIdent.getId) do return none
  let idxTerm ← getCode sliceJson `term
  let argCodes ← args.mapM (getCode · `term)
  return some ((valueFn, restFn), baseIdent, idxTerm, argCodes.extract 0 valueArgc, argCodes.extract 0 restArgc)

/-- Like `popCallParts?` but for a receiver that is a field of a mutable Name (`self.items.pop()`,
`obj.d.pop(k)`): returns the runtime pair, the object ident, the field's identifier, the field read, and
the value/rest args. The update rebuilds the object with the field replaced, as an attribute store
does. Under `--heap`, or for a field read through an `Optional`, it returns `none`. -/
def popCallFieldParts? (value : Json) :
    PygenM (Option ((Lean.Name × Lean.Name) × TSyntax `ident × TSyntax `ident × TSyntax `term
      × Array (TSyntax `term) × Array (TSyntax `term))) := do
  unless jsonNodeType? value == some "Call" do return none
  let .ok funcJson := value.getObjVal? "func" | return none
  unless jsonNodeType? funcJson == some "Attribute" do return none
  let .ok attr := funcJson.getObjValAs? String "attr" | return none
  let args := (value.getObjValAs? (Array Json) "args").toOption.getD #[]
  let some (valueFn, restFn, valueArgc, restArgc) ← popFnsFor? attr args false | return none
  let .ok receiverJson := funcJson.getObjVal? "value" | return none
  unless jsonNodeType? receiverJson == some "Attribute" do return none
  if receiverJson.getObjValAs? Bool "_unwrap_opt" == .ok true then return none
  if ← getHeapMode then return none
  let .ok baseJson := receiverJson.getObjVal? "value" | return none
  let .ok field := receiverJson.getObjValAs? String "attr" | return none
  unless jsonNodeType? baseJson == some "Name" do return none
  let baseIdent ← getCode baseJson `ident
  unless (← hasVar baseIdent.getId) do return none
  let fieldTerm ← getCode receiverJson `term
  let argCodes ← args.mapM (getCode · `term)
  return some ((valueFn, restFn), baseIdent, mkIdent field.toName, fieldTerm,
    argCodes.extract 0 valueArgc, argCodes.extract 0 restArgc)

/-- A user value+mutate method (`x = uf.union(a,b)`): the method returns `(value, self)`, so the
value is `(C.union uf a b).1` and the mutation reassigns `uf := (C.union uf a b).2`. Both read the
original receiver (bound-then-updated by the caller), so the pure method is evaluated twice. -/
def userValueMutatorRhsLowering? (value : Json) :
    PygenM (Option (TSyntax `term × TSyntax `doElem)) := do
  unless jsonNodeType? value == some "Call" do return none
  unless (value.getObjValAs? Bool "_is_value_mutator").toOption.getD false do return none
  let .ok funcJson := value.getObjVal? "func" | return none
  unless jsonNodeType? funcJson == some "Attribute" do return none
  let .ok attr := funcJson.getObjValAs? String "attr" | return none
  let .ok cls := value.getObjValAs? String "_receiver_class" | return none
  let .ok receiverJson := funcJson.getObjVal? "value" | return none
  unless jsonNodeType? receiverJson == some "Name" do return none
  let receiverIdent ← getCode receiverJson `ident
  unless (← hasVar receiverIdent.getId) do return none
  let args := (value.getObjValAs? (Array Json) "args").toOption.getD #[]
  let argCodes ← args.mapM (getCode · `term)
  let methodIdent : TSyntax `term := mkIdent (Name.mkStr (← suffixIfUserName cls).toName attr)
  let call ← `($methodIdent $receiverIdent $argCodes*)
  let valueTerm ← `($call |>.1)
  let update ← `(doElem| $receiverIdent:ident := $call |>.2)
  return some (valueTerm, update)

/-- Lower a call that both mutates its receiver and yields a value into a `(value, update)`
pair. They each read the *original* container, so the caller binds `value` first, then runs
`update`. Covers `container.pop(idx?)` and `deque.popleft()`, on a Name or `base[idx]` receiver. -/
def mutatingCallRhsLowering? (value : Json) :
    PygenM (Option (TSyntax `term × TSyntax `doElem)) := do
  if let some res ← userValueMutatorRhsLowering? value then return some res
  if let some ((valueFn, restFn), baseIdent, idxTerm, valueArgs, restArgs) ← popCallSubscriptParts? value then
    -- `d[c].popleft()`: read the list at `d[c]`, take its value, and rebuild `d` with the rest.
    let getIdent := mkIdent ``PastaLean.pyGetItem
    let setIdent := mkIdent ``PastaLean.pySetItem
    let recvTerm ← `($getIdent $baseIdent $idxTerm)
    let valueTerm ← `($(mkIdent valueFn) $recvTerm $valueArgs*)
    let update ← `(doElem| $baseIdent:ident := $setIdent $baseIdent $idxTerm ($(mkIdent restFn) $recvTerm $restArgs*))
    return some (valueTerm, update)
  if let some ((valueFn, restFn), baseIdent, fieldIdent, fieldTerm, valueArgs, restArgs) ←
      popCallFieldParts? value then
    -- `x = self.items.pop(k)`: read the field's value, and rebuild the object with the field popped.
    let valueTerm ← `($(mkIdent valueFn) $fieldTerm $valueArgs*)
    let restApplied ← `($(mkIdent restFn) $fieldTerm $restArgs*)
    let fields := #[← `(Lean.Parser.Term.structInstField| $fieldIdent:ident := $restApplied)]
    let update ← `(doElem| $baseIdent:ident := { $baseIdent:term with $fields:structInstField,* })
    return some (valueTerm, update)
  match ← popCallParts? value with
  | none =>
      -- A library member that both mutates its first arg and returns a value (`x = heapq.heappop(h)`),
      -- read from the `Libraries` mutator spec so no library names live in codegen.
      let some spec := (value.getObjVal? "func").toOption.bind libraryMutatorOf? | return none
      let some (valFn, restFn) := spec.valueRestFns? | return none
      let .ok args := value.getObjValAs? (Array Json) "args" | return none
      if args.size == 0 then return none
      let container := args[0]!
      let argsCodes ← args.mapM (getCode · `term)
      -- A `paired` mutator is ONE function returning `(value, rest)`, so both halves project it.
      let valueTerm ←
        if spec.paired then `(($(mkIdent valFn) $argsCodes*).1) else `($(mkIdent valFn) $argsCodes*)
      let restTerm ←
        if spec.paired then `(($(mkIdent restFn) $argsCodes*).2) else `($(mkIdent restFn) $argsCodes*)
      match jsonNodeType? container with
      -- `x = heapq.heappop(h)` on a plain heap variable: rebind it to the rest.
      | some "Name" =>
          let recvIdent ← getCode container `ident
          return some (valueTerm, ← `(doElem| $recvIdent:ident := $restTerm))
      -- `heappop(self.small)` on an attribute heap (value semantics): rebuild the object with
      -- the popped-rest field (`self := { self with small := (Converted.heappop self.small).2 }`).
      | some "Attribute" =>
          if ← getHeapMode then return none  -- heap object refs need a pointer-write; skip
          let .ok recv := container.getObjVal? "value" | return none
          let .ok attr := container.getObjValAs? String "attr" | return none
          unless jsonNodeType? recv == some "Name" do return none
          let recvIdent ← getCode recv `ident
          let attrId := mkIdent attr.toName
          let fields := #[← `(Lean.Parser.Term.structInstField| $attrId:ident := $restTerm)]
          return some (valueTerm,
            ← `(doElem| $recvIdent:ident := { $recvIdent:term with $fields:structInstField,* }))
      | _ => return none
  | some ((valueFn, restFn), receiverIdent, valueArgs, restArgs) =>
      let valueIdent := mkIdent valueFn
      let restIdent := mkIdent restFn
      let valueTerm ← `($valueIdent $receiverIdent $valueArgs*)
      let update ← `(doElem| $receiverIdent:ident := $restIdent $receiverIdent $restArgs*)
      return some (valueTerm, update)

end PastaLean
