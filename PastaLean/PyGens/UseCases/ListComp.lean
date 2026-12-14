import PastaLean.Imports
import PastaLean.Codegen
import PastaLean.PyGens.Basic
import PastaLean.PyGens.Core.Utils
import PastaLean.PyGens.Core.Assign

open Lean Meta Elab Term Qq Std

namespace PastaLean

/-! ## Comprehension lowering strategy + the imperative fallback

A comprehension is a *value*, lowered to a pure `iterable.map (fun x => elt)` / `.flatMap` (below). That
only works when `elt` is a pure expression. When `elt` **changes state** — a value-and-mutate call
(`x.pop()`, `heappop`) or a walrus (`y := …`) — a pure `map` is wrong: each would run the side effect at
map-time, once per element, but the *result* value must still flow out.

The fallback, then, is to **open the comprehension into an explicit loop**:
`[x.pop() for x in xs]` → `acc = []` `for x in xs: acc.append(x.pop())`, after which the ordinary
statement lowering handles the `pop`. Because the mutation usually targets *outer* state (`mapper[k]`),
the loop must live in the enclosing mutable scope — so the opening is done by the pre-pass
`Desugar.unfoldMutatingComprehension`, NOT here (a term-level `do` block could not mutate that outer
state). Desugar can only open a comprehension in a **once-evaluated** position (`return […]`, `x = […]`,
a direct `f(…)` argument); an element that mutates but sits inside an `if`-expression / lambda / nested
comprehension is per-branch or per-call, so opening it would run the effect at the wrong time.

`imperativeComprehensionElement` is the authoritative test for "cannot be a pure map"; the codegen path
below rejects any such element that reaches it (i.e. the un-openable residual) with a clear message,
rather than emitting a `pop()`-as-subexpression error from deep in the call lowering. -/
partial def imperativeComprehensionElement (j : Json) : Bool :=
  let hitHere : Bool :=
    match jsonNodeType? j with
    | some "NamedExpr" => true
    | some "Call" =>
        (j.getObjValAs? Bool "_is_value_mutator" |>.toOption |>.getD false) ||
        (match (j.getObjVal? "func").toOption with
         | some f =>
             (jsonNodeType? f == some "Attribute"
               && (match f.getObjValAs? String "attr" with
                   | .ok a => #["pop", "popleft"].contains a
                   | _ => false)
               && (match (f.getObjVal? "value").toOption with
                   | some r => #["Name", "Subscript"].contains (jsonNodeType? r |>.getD "")
                   | none => false))
             -- A library mutator with value functions (`valueRest?` or `paired`) yields a value and
             -- mutates (`heappop`, `heappushpop`).
             || (libraryMutatorOf? f).any (·.valueRestFns?.isSome)
         | none => false)
    | _ => false
  hitHere || (match j with
    | .arr xs => xs.any imperativeComprehensionElement
    | .obj fs => fs.toList.any (fun (_, v) => imperativeComprehensionElement v)
    | _ => false)

/-- Access position `i` of a comprehension pair: `pyListGetItem` (Python list-index) when the target
was marked `_list_unpack` (`for a,b in edges`, `edges : list[list[int]]`), else `Prod` projection —
mirroring `forTargetBinder`, so a comprehension over a list-of-lists doesn't wrongly emit `Prod.fst`. -/
def compAccessTerm (listUnpack : Bool) (pairIdent : TSyntax `ident) (i n : Nat) : PygenM (TSyntax `term) := do
  if listUnpack then
    let iStx ← intToStx (i : Int)
    `($(mkIdent ``PastaLean.pyListGetItem) $pairIdent $iStx)
  else tupleAccessTerm pairIdent i n

/-- Destructure `source` according to a comprehension target, wrapping `body` in the resulting
`let` bindings. Recurses through nested tuples (`for a, (b, c) in …`): each tuple level binds its
value to a fresh pair name so projections aren't recomputed, then unpacks each position. -/
partial def destructureCompTarget (targetJson : Json) (source : TSyntax `term) (body : TSyntax `term) :
    PygenM (TSyntax `term) := do
  match jsonNodeType? targetJson with
  | some "Name" =>
      let ident ← getCode targetJson `ident
      `(let $ident := $source; $body)
  | some "Tuple" =>
      let .ok elts := targetJson.getObjValAs? (Array Json) "elts" | throwError
        s!"Tuple comprehension target does not have an 'elts' field: {targetJson}"
      if elts.size < 2 then
        throwError "Tuple comprehension target must have at least two elements."
      let n := elts.size
      let listUnpack := targetJson.getObjValAs? Bool "_list_unpack" == .ok true
      let pairIdent := mkIdent (← freshName `_pair)
      let mut result := body
      for i in (List.range n).reverse do
        let acc ← compAccessTerm listUnpack pairIdent i n
        result ← destructureCompTarget elts[i]! acc result
      `(let $pairIdent := $source; $result)
  | _ =>
      throwError s!"Unsupported comprehension target: {targetJson}"

/-- Build a lambda binder for a comprehension target. Tuple unpacking is lowered with
intermediate pair bindings so later clauses can use the unpacked names. -/
def listCompTargetLambda (targetJson : Json) (body : TSyntax `term) :
    PygenM (TSyntax `term) := do
  match jsonNodeType? targetJson with
  | some "Name" =>
      let targetIdent ← getCode targetJson `ident
      -- Ascribe the binder to the iterable's element type (`_ty`, stamped by TypeInfer), so
      -- `for group in (groups : List String)` yields `group : String`, not the default.
      match ← (jsonFieldOption targetJson "_ty").mapM (fun ann => pyTypeSyntax? (TypeInfer.ofAnnotation ann)) with
      | some (some ty) => `(fun ($targetIdent : $ty) => $body)
      | _ => `(fun $targetIdent => $body)
  | some "Tuple" =>
      -- Bind the lambda parameter directly as the pair and project each position (a flat tuple
      -- unpacks with no extra `let`); nested tuple elements recurse via `destructureCompTarget`.
      let .ok elts := targetJson.getObjValAs? (Array Json) "elts" | throwError
        s!"Tuple comprehension target does not have an 'elts' field: {targetJson}"
      if elts.size < 2 then
        throwError "Tuple comprehension target must have at least two elements."
      let n := elts.size
      let listUnpack := targetJson.getObjValAs? Bool "_list_unpack" == .ok true
      let pairIdent := mkIdent (← freshName `_pair)
      let mut result := body
      for i in (List.range n).reverse do
        result ← destructureCompTarget elts[i]! (← compAccessTerm listUnpack pairIdent i n) result
      -- Ascribe the pair param to the iterable's element type (`_pair_ty`, stamped by TypeInfer), so
      -- the body doesn't pin it wrong (`c *ₚ v` over `sorted(cnt.items())` would default to `ℤ × ℤ`).
      match ← (jsonFieldOption targetJson "_pair_ty").mapM (fun ann => pyTypeSyntax? (TypeInfer.ofAnnotation ann)) with
      | some (some ty) => `(fun ($pairIdent : $ty) => $result)
      | _ => `(fun $pairIdent => $result)
  | _ =>
      throwError s!"Unsupported comprehension target: {targetJson}"

/-- `[x for x in xs if p x]` maps the loop target to itself, so the `map` is the identity and the
filtered iterable *is* the result. Detects that so the emitted term is `xs.filter p`, not
`(xs.filter p).map fun x => x`. -/
def identityComprehensionElement (targetJson eltJson : Json) : Bool :=
  match jsonNodeType? targetJson, jsonNodeType? eltJson with
  | some "Name", some "Name" =>
      match targetJson.getObjValAs? String "id", eltJson.getObjValAs? String "id" with
      | .ok t, .ok e => t == e
      | _, _ => false
  | _, _ => false

/-- Does `json` contain a call stamped as an action (`effect_mode`)? -/
private partial def containsEffectCall (json : Json) : Bool :=
  (jsonNodeType? json == some "Call" && (json.getObjValAs? String "effect_mode").isOk)
    || (match json with
        | .arr xs => xs.any containsEffectCall
        | .obj fs => fs.toList.any (fun (_, v) => containsEffectCall v)
        | _ => false)

/-- Apply a comprehension generator's `pyIter` normalization and `if`-clause filters to an
already-lowered base iterable term `baseIter`. Factored out so the same logic applies whether
the iterable is pure or has been awaited from an `IO` action. -/
def comprehensionFilterOver (compJson : Json) (baseIter : TSyntax `term) : PygenM (TSyntax `term) := do
  let .ok targetJson := compJson.getObjValAs? Json "target" | throwError
    s!"comprehension node does not have a 'target' field: {compJson}"
  let .ok iterJson := compJson.getObjValAs? Json "iter" | throwError
    s!"comprehension node does not have an 'iter' field: {compJson}"
  let .ok ifsJson := compJson.getObjValAs? Json "ifs" | throwError
    s!"comprehension node does not have an 'ifs' field: {compJson}"
  -- Normalize the iterable through `pyIter` so `List.map`/`filter`/`flatMap` always receive a
  -- `List` and the element type is governed uniformly by the `PyIterable` instances (a string
  -- yields one-character strings, a dict yields keys). `range(...)` already lowers to a
  -- `List Int`, so it is passed through directly.
  let iterCode ←
    if isRangeIter iterJson then pure baseIter
    else `($(mkIdent ``pyIter) $baseIter)
  -- The filter is a pure `List.filter` lambda: a condition that calls an action cannot run in it.
  if let .arr arr := ifsJson then
    if arr.any containsEffectCall then
      throwError "a comprehension condition that calls a function which can raise or do I/O is not \
        supported; write the loop with an if statement."
  -- Each `if` clause is a truthiness context, so a bare non-bool (`if cnt[x+1]`) needs `pyTruthy`.
  let ifTerms ← match ifsJson with
    | .arr arr => arr.mapM (fun ifJson => do
        truthyConditionTerm ifJson (← withPropCondition true (getCode ifJson `term)))
    | _ => throwError s!"comprehension node 'ifs' field is not an array: {ifsJson}"
  if ifTerms.isEmpty then
    pure iterCode
  else
    let mut predicate := ifTerms[0]!
    for ifTerm in ifTerms.toList.drop 1 do
      predicate ← `($predicate && $ifTerm)
    let predicateLambda ← listCompTargetLambda targetJson predicate
    `(List.filter $predicateLambda $iterCode)

/-- Filter a generator iterable through all of its `if` clauses, after normalizing it via `pyIter`. -/
def comprehensionIterSyntax (compJson : Json) : PygenM (TSyntax `term) := do
  let .ok iterJson := compJson.getObjValAs? Json "iter" | throwError
    s!"comprehension node does not have an 'iter' field: {compJson}"
  -- A heap container ref iterable derefs the same way the `for`-loop path does
  -- (`for g in fs` → `pyIter (← readRefM fs)`); value mode leaves it untouched.
  let baseIter ← match ← heapContainerDeref? iterJson with
    | some deref => pure deref
    | none => getCode iterJson `term
  comprehensionFilterOver compJson baseIter

/-- Recursively lower a Python list/generator comprehension through all generators.

A comprehension is a *value*, so its element and `if` clauses must stay `Bool` even when the
comprehension sits inside an `if`/`while` test (where comparisons otherwise lower to `Prop`).
Without resetting, `if all(a == b for a, b in ps):` builds a `List Prop`. -/
def lowerComprehensionClauses (eltJson : Json) (generators : List Json) :
    PygenM (TSyntax `term) := withPropCondition false do
  -- The imperative fallback: a state-changing element can only be lowered by OPENING the comprehension
  -- into a loop (done by `Desugar.unfoldMutatingComprehension` in a once-evaluated position). If one
  -- reaches codegen it sat in a position that cannot be opened soundly — reject clearly.
  if imperativeComprehensionElement eltJson then
    throwError "comprehension element changes state (a `pop()`/mutating call or `:=` walrus): it is \
      auto-opened into a loop only in a once-evaluated position (`return […]`, `x = […]`, or a direct \
      `f(…)` argument). Here it sits inside a conditional / lambda / nested comprehension, where \
      opening it would run the effect at the wrong time — rewrite it as an explicit loop."
  match generators with
  | [] =>
      let eltCode ← getCode eltJson `term
      `([$eltCode])
  | compJson :: rest => do
      let .ok targetJson := compJson.getObjValAs? Json "target" | throwError
        s!"comprehension node does not have a 'target' field: {compJson}"
      let .ok iterJson := compJson.getObjValAs? Json "iter" | throwError
        s!"comprehension node does not have an 'iter' field: {compJson}"
      if rest.isEmpty then
        let eltCode ← getCode eltJson `term
        -- Inside a memoized `@cache` body, an element with a recursive self-call lowers to
        -- `(← worker …)`; wrap the element in `do return …` so that `←` scopes to the mapper lambda,
        -- run the comprehension with `mapM`, and await the whole list — memoizing DP like
        -- `max([… + dfs(j) for j in …])`.
        let memoComp ← match ← getMemoizeSelf with
          | some (memoName, _) => pure (jsonCallsName memoName eltJson)
          | none => pure false
        -- A comprehension element that AWAITS (`[trie.search(w) for w in words]` under `--heap`, or a
        -- memoized self-call) cannot sit in a plain `.map` lambda (`fun w => (← search)` can't lift the
        -- `←`). Run it with `mapM` over `do return <elt>` and await the whole list, so the effect threads.
        let effectfulElt := memoComp || ((← getHeapMode) && jsonUsesHeapEffect eltJson)
        if effectfulElt then
          let mapper ← listCompTargetLambda targetJson (← `((do return $eltCode)))
          let baseIter ←
            match ← heapContainerDeref? iterJson with
            | some deref => pure deref
            | none =>
              if jsonUsesIOEffect iterJson then inlineEffectfulTerm iterJson
              else getCode iterJson `term
          let filtered ← comprehensionFilterOver compJson baseIter
          return ← `((← ($filtered).mapM $mapper))
        let mapper ← listCompTargetLambda targetJson eltCode
        let mapMethod := if jsonUsesMonadicEffect eltJson then mkIdent `mapM else mkIdent `map
        -- `[f(x) for x in input().split()]`: the iterable is IO. Lower it with an inline `←`
        -- (the codebase's convention for IO values), which binds in the enclosing `do`, so the
        -- map/filter run over the awaited `List` rather than a raw `IO (List _)`.
        let baseIter ←
          match ← heapContainerDeref? iterJson with
          | some deref => pure deref
          | none =>
            if jsonUsesIOEffect iterJson then inlineEffectfulTerm iterJson
            else getCode iterJson `term
        let filtered ← comprehensionFilterOver compJson baseIter
        -- `[x for x in xs if …]`: the map is the identity, so the filtered iterable is the answer.
        if mapMethod.getId == `map && identityComprehensionElement targetJson eltJson then
          return filtered
        -- Emit dot-form `iterable.map (fun x => …)` so the iterable (whose element type is known,
        -- e.g. `List ℤ`) elaborates first and *binds* the lambda's parameter type. With the
        -- prefix form `List.map (fun x => …) iterable`, an operator default-instance (e.g. the
        -- `Rat` default on `*ₚ`) would prematurely pin the unconstrained `x` to `ℚ`, forcing
        -- `pyIter a` to yield `ℚ` and failing against `List ℤ`.
        `(($filtered).$mapMethod:ident $mapper)
      else
        let iterCode ← comprehensionIterSyntax compJson
        let nested ← lowerComprehensionClauses eltJson rest
        let binder ← listCompTargetLambda targetJson nested
        -- Dot-form `iterable.flatMap (fun x => …)` (not prefix `List.flatMap (fun x => …) iterable`)
        -- so the iterable's known element type binds the lambda parameter before an operator
        -- default-instance (e.g. the `Rat` default on `*ₚ`) can pin it — same fix as the `.map`
        -- path above, needed for multi-clause comprehensions like `[x*y for x in xs for y in ys]`.
        `(($iterCode).flatMap $binder)

@[pygen "ListComp"]
def listCompSyntax : (kind : SyntaxNodeKind) → Json →
    PygenM (TSyntax kind)
  | `term, json => do
      let .ok eltJson := json.getObjValAs? Json "elt" | throwError
        s!"ListComp node does not have an 'elt' field: {json}"
      let .ok generatorsJson := json.getObjValAs? Json "generators" | throwError
        s!"ListComp node does not have a 'generators' field: {json}"
      match generatorsJson with
      | .arr arr =>
          let listCode ← lowerComprehensionClauses eltJson arr.toList
          -- An `array_ok` comprehension (a 2D-DP row builder) materialises as an `Array` in the run
          -- twin, so nested `f[i][j]=v` can update in place; `_seq` is set only in `approx` mode.
          if (json.getObjValAs? String "_seq" == .ok "array") && (← getNumericMode) == .approx then
            `($listCode |>.toArray)
          else pure listCode
      | _ => throwError s!"ListComp node 'generators' field is not an array: {generatorsJson}"
  | _, _ => throwError s!"Unsupported syntax category for ListComp node"

@[pygen "GeneratorExp"]
def generatorExpSyntax : (kind : SyntaxNodeKind) → Json →
    PygenM (TSyntax kind)
  | `term, json => listCompSyntax `term json
  | _, _ => throwError s!"Unsupported syntax category for GeneratorExp node"

@[pygen "SetComp"]
def setCompSyntax : (kind : SyntaxNodeKind) → Json →
    PygenM (TSyntax kind)
  | `term, json => do
      -- A set comprehension lowers exactly like a list comprehension, then the resulting list is
      -- deduplicated into the (list-backed) set runtime, matching `{f(x) for x in …}`.
      let .ok eltJson := json.getObjValAs? Json "elt" | throwError
        s!"SetComp node does not have an 'elt' field: {json}"
      let .ok generatorsJson := json.getObjValAs? (Array Json) "generators" | throwError
        s!"SetComp node does not have a 'generators' field: {json}"
      let listCode ← lowerComprehensionClauses eltJson generatorsJson.toList
      `($(mkIdent ``PastaLean.pySetFromList) $listCode)
  | _, _ => throwError s!"Unsupported syntax category for SetComp node"

@[pygen "DictComp"]
def dictCompSyntax : (kind : SyntaxNodeKind) → Json →
    PygenM (TSyntax kind)
  | `term, json => do
      -- A dict comprehension `{k: v for x in …}` lowers like a list comprehension whose element
      -- is the pair `(k, v)`, producing a `List (κ × ν)`, then builds an insertion-ordered dict from
      -- the pairs (a repeated key keeps its first position and takes its last value, as in Python).
      let .ok keyJson := json.getObjValAs? Json "key" | throwError
        s!"DictComp node does not have a 'key' field: {json}"
      let .ok valueJson := json.getObjValAs? Json "value" | throwError
        s!"DictComp node does not have a 'value' field: {json}"
      let .ok generatorsJson := json.getObjValAs? (Array Json) "generators" | throwError
        s!"DictComp node does not have a 'generators' field: {json}"
      -- Synthesize a `(key, value)` tuple element and reuse the list-comprehension lowering.
      let pairElt := Json.mkObj [("node_type", Json.str "Tuple"),
        ("elts", Json.arr #[keyJson, valueJson])]
      let pairsCode ← lowerComprehensionClauses pairElt generatorsJson.toList
      `($(mkIdent ``PastaLean.PyDict.ofList) $pairsCode)
  | _, _ => throwError s!"Unsupported syntax category for DictComp node"

@[pygen "Range"]
def rangeSyntax : (kind : SyntaxNodeKind) → Json →
    PygenM (TSyntax kind)
  | `term, json => do
      let .ok argsArray := json.getObjValAs? (Array Json) "args" | throwError
        s!"Range node does not have an 'args' field or it is not a JSON array: {json}"
      let argCodes ← argsArray.mapM (fun argJson => getCode argJson `term)
      let pyRangeIdent := mkIdent ``pyRange
      let mkRange : Array (TSyntax `term) → PygenM (TSyntax `term) := fun resolved => do
        match resolved.size with
        | 1 => `($pyRangeIdent $(resolved[0]!))
        | 2 => `($pyRangeIdent $(resolved[1]!) $(resolved[0]!))
        | 3 => `($pyRangeIdent $(resolved[1]!) $(resolved[0]!) $(resolved[2]!))
        | _ => throwError "range expects between one and three positional arguments."
      -- `range(int(input()))` has an IO argument; lift the whole call into `IO (List Int)`
      -- by awaiting the argument, so the iterable can be bound with `←` instead of passing a
      -- raw `IO Int` to `pyRange`.
      if argsArray.any basicJsonUsesIOEffect then
        buildIOPureApplicationFromArgs argsArray argCodes mkRange
      else
        mkRange argCodes
  | _, _ => throwError s!"Unsupported syntax category for Range node"

end PastaLean
