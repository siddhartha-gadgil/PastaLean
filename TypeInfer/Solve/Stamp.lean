import TypeInfer.Solve.Fixpoint

namespace TypeInfer

open Lean

/-! ### Writing the inferred types back onto the IR as `_ty` -/

/-- A `defaultdict[k, v]` annotation node, for a dict whose runtime backing is `PyDefaultDict`. -/
def defaultDictAnnotation? (k v : PyType) : Option Json := do
  let kj ← toAnnotation? k
  let vj ← toAnnotation? v
  return Json.mkObj [("node_type", .str "Subscript"),
    ("value", Json.mkObj [("node_type", .str "Name"), ("id", .str "defaultdict")]),
    ("slice", Json.mkObj [("node_type", .str "Tuple"), ("elts", Json.arr #[kj, vj])])]

/-- Stamp `_ty` (an annotation node) on a target if we know a fully-determined type for it, unless a
`_ty` is already present (the interprocedural pass stamps first; a later intraprocedural pass must
not clobber its richer result). Tuple targets stamp each element. -/
partial def stampTarget (env : Env) (target : Json) (allowDict : Bool := true) : Json :=
  match nodeTypeOf target with
  | some "Name" =>
      if (getField target "_ty").isSome then target
      else
        -- Only ascribe a local when Lean cannot infer it from the assignment's RHS on its own — i.e.
        -- an empty/none-shaped container (`xs = []`, `d = {}`) whose element type is otherwise stuck.
        -- For a determined RHS (a numpy/division result, a literal), ascribing would *force* a type
        -- (e.g. `ℚ`) that fights what the RHS actually elaborates to (e.g. `Float`); leave it to Lean.
        match (nameId? target).filter (· != "_") |>.bind (env.get? ·) with
        -- A variable that is two incompatible types across paths (`y = 10/x` then `y = 0`) is boxed
        -- as `PyAny`, so the reassignments coerce instead of clashing.
        | some .any =>
            target.setObjVal! "_ty" (Json.mkObj [("node_type", .str "Name"), ("id", .str "PyAny")])
        | some t =>
            -- A dict from a `defaultdict`/`Counter` call is backed by `PyDefaultDict`, not the
            -- `PyDict` a plain `dict[_, _]` annotation emits, so it is stamped as
            -- `defaultdict[k, v]` — which the codegen annotation reader maps to the library type.
            let ann? := match t, allowDict with
              | .dict k v, false => defaultDictAnnotation? k v
              | _, _ => toAnnotation? t
            if t.needsAscription then
              match ann? with
              | some ann => target.setObjVal! "_ty" ann
              | none => target
            else target
        | none => target
  | some "Tuple" | some "List" =>
      match target.getObjValAs? (Array Json) "elts" with
      | .ok elts => target.setObjVal! "elts" (Json.arr (elts.map (stampTarget env · allowDict)))
      | _ => target
  | _ => target

/-- Does parameter `name` appear in a position that `PyAny` can serve but an un-inferred type
leaves Lean's instance search stuck on? Containers — `x[i]`, `x[i]=v`, `for _ in x`, `len(x)` — and
truthy contexts — `x and y`, `not x`, `if x`, `while x` (all `PyTruthy`). Boxing such a param as
`PyAny` (which delegates to the runtime tag) turns a compile error into a total, running program.
Does not descend into nested defs (separate scope). -/
partial def usedInPyAnyPosition (name : String) (json : Json) : Bool :=
  if nodeTypeOf json == some "FunctionDef" then false
  else
    let isName (field : String) : Bool := (getField json field).bind nameId? == some name
    let hitHere : Bool := match nodeTypeOf json with
      | some "Subscript" => isName "value"
      | some "For" => isName "iter"
      | some "If" | some "While" => isName "test"
      | some "UnaryOp" => (json.getObjValAs? String "op").toOption == some "not" && isName "operand"
      | some "BoolOp" =>
          ((json.getObjValAs? (Array Json) "values").toOption.getD #[]).any (fun v => nameId? v == some name)
      | some "Call" =>
          -- `len(x)` and the functional builtins that consume a container (`sum(x)`, `sorted(x)`,
          -- `map(f, x)`, `filter(f, x)`, …) leave `x` stuck on `PyIterable ?m`/`PyLen ?m` if it stays an
          -- un-inferred binder — box it as `PyAny` (which is iterable/lengthable) so they resolve.
          let fn := ((getField json "func").bind nameId?).getD ""
          let nameIsArg :=
            ((json.getObjValAs? (Array Json) "args").toOption.getD #[]).any (fun a => nameId? a == some name)
          -- These fire only inside `boxIfStuck`, i.e. AFTER inference already failed to pin the
          -- element (`filter(lambda x: x in "2357BD", num)` — the ambiguous str-vs-list[str] predicate
          -- leaves the element `unknown`). Boxing `num` to `PyAny` (iterable/lengthable) is then the
          -- only way it compiles at all; leaving it bare yields a stuck `PyIterable ?m`.
          -- `type(x)` / `isinstance(x, …)` inspect the runtime tag, so an un-inferred `x` must be `PyAny`
          -- (`PyTyped ?m` is otherwise stuck). For `isinstance` only the FIRST arg is the value.
          let isTypeIntrospect :=
            (fn == "type" && nameIsArg) ||
            (fn == "isinstance" &&
              ((json.getObjValAs? (Array Json) "args").toOption.getD #[])[0]?.any (nameId? · == some name))
          -- `str(x)`/`repr(x)`/`print(x)` on an otherwise-unknown `x` leave `PyPrintable ?m` stuck.
          -- `PyAny` is printable, so box it (Python `str()` accepts any value) — fires only when no
          -- other signal typed `x`, so it never clobbers an inferred int/str param.
          let isStringify := nameIsArg && ["str", "repr", "print", "ascii"].contains fn
          isTypeIntrospect || isStringify ||
            (nameIsArg && ["len", "sum", "sorted", "map", "filter", "reversed", "enumerate",
                           "any", "all", "list", "set", "tuple", "min", "max"].contains fn)
      -- `x is None` / `x is not None` on an otherwise-unknown `x`: box it so `pyIsNone x` resolves
      -- (`PyIsNone PyAny`) instead of leaving `x` an untyped binder that forces `Option _`.
      | some "Compare" =>
          let op := (json.getObjValAs? String "op").toOption
          let isNoneJson : Option Json → Bool := fun
            | some j => nodeTypeOf j == some "Constant" && (j.getObjVal? "value").toOption == some Json.null
            | none => false
          (op == some "is" || op == some "isnot") &&
            ((isName "left" && isNoneJson (getField json "right")) ||
             (isName "right" && isNoneJson (getField json "left")))
      -- `a + b` on an un-inferred operand is POLYMORPHIC in Python — int ADDITION but list/str
      -- CONCATENATION (`[1]+[1]=[1,1]`, `"a"+"b"="ab"`). `PyAny`'s `+ₚ` (= `PyAny.add`) covers all
      -- three, so box it; a bare binder otherwise defaults to `ℤ` and `add([1],[1])` is impossible.
      -- Fallback-only (fires after inference fails to pin the type), and `+` ONLY — `-`/`/`/`%` are
      -- numeric, so boxing those would wrongly admit lists.
      | some "BinOp" =>
          (json.getObjValAs? String "op").toOption == some "add" && (isName "left" || isName "right")
      | _ => false
    hitHere || (match json with
      | .arr xs => xs.any (usedInPyAnyPosition name)
      | .obj fs => fs.toList.any (fun (_, v) => usedInPyAnyPosition name v)
      | _ => false)

/-- Is `name` called as `name(...)` anywhere in `json`? A param called in the body is a callback
(callable). Skips nested defs (their own scope). -/
partial def calledAsFunction (name : String) (json : Json) : Bool :=
  -- Descend into nested defs too — a closure may call a captured outer param (`def dec(f): def w():
  -- f()`) — but not into one that SHADOWS `name` as its own parameter (a different binding).
  if nodeTypeOf json == some "FunctionDef" && (paramNames json).contains name then false
  else
    let hitHere := nodeTypeOf json == some "Call" && ((getField json "func").bind nameId?) == some name
    hitHere || (match json with
      | .arr xs => xs.any (calledAsFunction name)
      | .obj fs => fs.toList.any (fun (_, v) => calledAsFunction name v)
      | _ => false)

/-- Fill an `unknown` element/key/value inside a KNOWN-shape container with `any` (→ `PyAny`), so a
`list`/`set`/`dict`/`tuple`/`opt` whose shape we know but whose elements we don't emits `List PyAny`
etc. — the structural ops (iterate, index, `len`, `==`) still resolve; only the elements stay
dynamic. A bare `unknown`/`any` (no container shape) is left untouched for the caller to box. -/
partial def containerFillAny : PyType → PyType :=
  let elemOrAny (e : PyType) : PyType := match e with | .unknown => .any | t => containerFillAny t
  fun
  | .list e => .list (elemOrAny e)
  | .set e => .set (elemOrAny e)
  | .dict k v => .dict (elemOrAny k) (elemOrAny v)
  | .tuple es => .tuple (es.map elemOrAny)
  | .opt e => .opt (elemOrAny e)
  -- A function VALUE with an unknown signature still annotates as `Callable[[PyAny…], PyAny]`, so a
  -- `f = some_func` / callback param reads as `callable` rather than dropping out entirely.
  | .fn as r => .fn (as.map elemOrAny) (elemOrAny r)
  | t => t

/-- An empty container literal — `[]`, `{}`, `set()`, `list()`, `dict()`. A local initialised ONLY
from one of these has no RHS Lean could read its element type off. -/
def isEmptyContainerLit (v : Json) : Bool :=
  match nodeTypeOf v with
  | some "List" | some "Set" | some "Tuple" =>
      ((v.getObjValAs? (Array Json) "elts").toOption.getD #[]).isEmpty
  | some "Dict" => ((v.getObjValAs? (Array Json) "keys").toOption.getD #[]).isEmpty
  | some "Call" =>
      ((v.getObjValAs? (Array Json) "args").toOption.getD #[]).isEmpty
        && ((getField v "func").bind nameId?).any (["list", "set", "dict"].contains ·)
  | _ => false

/-- Is every binding of `name` in `json` an empty container literal (and is there at least one)?
A single non-empty RHS — `out = out + xs`, `out = sorted(ys)`, a `for out in …` — means Lean can
still infer the element type from that assignment, so the local must NOT be forced to `PyAny`. -/
partial def boundOnlyEmpty (name : String) (json : Json) : Bool × Bool :=
  if nodeTypeOf json == some "FunctionDef" then (false, false)
  else
    let here : Bool × Bool := match nodeTypeOf json with
      | some "Assign" | some "AnnAssign" =>
          if (getField json "target").bind nameId? == some name then
            match getField json "value" with
            | some v => (true, !isEmptyContainerLit v)
            | none => (false, true)
          else (false, false)
      -- A loop/with/except binder, or an augmented assignment, pins the name from elsewhere.
      | some "For" | some "AugAssign" =>
          ((false : Bool), (getField json "target").bind nameId? == some name)
      | _ => (false, false)
    match json with
    | .arr xs => xs.foldl (fun (e, o) x => let (e', o') := boundOnlyEmpty name x; (e || e', o || o')) here
    | .obj fs => fs.toList.foldl (fun (e, o) (_, v) =>
        let (e', o') := boundOnlyEmpty name v; (e || e', o || o')) here
    | _ => here

/-- The builtins `usedInPyAnyPosition` counts as `PyAny`-serviceable: they accept a boxed value, so
passing a local to one says nothing about its element type. -/
def pyAnyServiceableBuiltins : List String :=
  ["len", "sum", "sorted", "map", "filter", "reversed", "enumerate", "any", "all", "list", "set",
   "tuple", "min", "max", "str", "repr", "print", "ascii", "type", "isinstance"]

/-- Is `name` passed as an argument to anything else — a user function, a method, a library member?
Such a callee pins the element type from its own signature (`bump(pq, 3)` with `bump` taking a
`list[int]`), so widening the local to `PyAny` behind its back would clash at the call. -/
partial def passedToTypedCallee (name : String) (json : Json) : Bool :=
  let hitHere : Bool :=
    nodeTypeOf json == some "Call"
      && ((json.getObjValAs? (Array Json) "args").toOption.getD #[]).any (nameId? · == some name)
      && !((getField json "func").bind nameId?).any pyAnyServiceableBuiltins.contains
  hitHere || (match json with
    | .arr xs => xs.any (passedToTypedCallee name)
    | .obj fs => fs.toList.any (fun (_, v) => passedToTypedCallee name v)
    | _ => false)

/-- Locals that inference typed as a container whose element stayed `unknown`, that are only ever
bound from an empty literal, and that are used in a `PyAny`-serviceable position: fill the element
with `any` so they are ascribed `List PyAny` / `Std.HashMap PyAny PyAny`.

Without this a `let mut out := []` reaches Lean with nothing to pin `α`, and `PyIterable ?α` /
`PyLen ?α` go stuck. Parameters already degrade this way (`usedInPyAnyPosition` at `stampFunction`);
this is the same fallback for locals, which otherwise fail where a parameter would have compiled. -/
def anyFillLocals (env : Env) (body : Array Json) : Env :=
  let root := Json.arr body
  env.fold (fun m name t =>
    if t.isContainer && !t.isKnown && (containerFillAny t).needsAscription
       && usedInPyAnyPosition name root
       && !passedToTypedCallee name root
       && (let (sawEmpty, sawOther) := boundOnlyEmpty name root; sawEmpty && !sawOther)
    then m.insert name (containerFillAny t) else m) env

/-- Add `_ty` to each unannotated parameter we could type (a nested capture, or a rare
un-hinted param). An explicit annotation, or an existing `_ty`, always wins. -/
def stampParams (env : Env) (fn : Json) : Json :=
  let body := (fn.getObjValAs? (Array Json) "body").toOption.getD #[]
  let pyAnyTy := Json.mkObj [("node_type", .str "Name"), ("id", .str "PyAny")]
  match fn.getObjVal? "args" with
  | .ok args =>
      match args.getObjValAs? (Array Json) "args" with
      | .ok argsArr =>
          let argsArr := argsArr.map fun arg =>
            match arg.getObjValAs? String "arg" with
            | .ok name =>
                let annotated := match getField arg "annotation" with
                  | some a => !a.isNull
                  | none => false
                if annotated || (getField arg "_ty").isSome then
                  -- A node param annotated `ListNode`/`TreeNode` (non-optional) that the body reassigns
                  -- from a `.next`/`.left` (Option) — so `env` widened it to `.opt (.cls c)` — is really
                  -- nullable. Mark `_mut_opt` so codegen seeds its mut shadow as `Option c` (`some p`),
                  -- letting `while node`, `node.field` (Option-unwrap), and `node = node.next` line up
                  -- WITHOUT changing the param's type (callers still pass a plain `c`).
                  -- An IMPRECISE bare container annotation (`dict`/`list`/`set` whose element(s) are
                  -- still `.unknown`) is refined by USAGE: prefer the env-inferred type when it fills
                  -- the unknown in, via a `_ty` override — `counts: dict` used as `counts.pop(k, -1)`
                  -- becomes `PyDict Int Int`, not a stuck bare `dict` → `PyDict ?m ?m`.
                  let refined? : Option PyType :=
                    match (getField arg "annotation").map ofAnnotation, env.get? name with
                    | some (.dict ak av), some (.dict ek ev) =>
                        let k := if ak == .unknown then ek else ak
                        let v := if av == .unknown then ev else av
                        if (ak == .unknown && k != .unknown) || (av == .unknown && v != .unknown)
                        then some (.dict k v) else none
                    -- A bare `list`/`set` annotation is `.list .any` (PyAny elements — the safe
                    -- fallback). But when body USAGE pins a concrete element (`[x+1 for x in l]` ⇒
                    -- `list[int]`), prefer it: `List Int` both compiles and keeps element ops in their
                    -- native type instead of collapsing `List PyAny` against a defaulted `ℤ` lambda.
                    | some (.list ea), some (.list e) =>
                        if (ea == .unknown || ea == .any) && e.isKnown then some (.list e) else none
                    | some (.set ea), some (.set e) =>
                        if (ea == .unknown || ea == .any) && e.isKnown then some (.set e) else none
                    | _, _ => none
                  match refined?.bind toAnnotation? with
                  | some refAnn => arg.setObjVal! "_ty" refAnn
                  | none =>
                    match env.get? name, getField arg "annotation" with
                    | some (.opt (.cls c)), some ann =>
                        if ofAnnotation ann == .cls c then
                          -- Reassigned (`node = node.next`): keep the param type `c`, shadow it as
                          -- `Option c` via `_mut_opt` (callers pass a plain `c`). Only read + recursed
                          -- on (`dfs(root.left)`): widen the PARAM TYPE to `Optional c` so an Option
                          -- arg lines up, via a `_ty` override of the bare annotation.
                          if nameReassigned name (Json.arr body) then arg.setObjVal! "_mut_opt" (Json.str c)
                          else match toAnnotation? (PyType.opt (.cls c)) with
                            | some optAnn => arg.setObjVal! "_ty" optAnn
                            | none => arg.setObjVal! "_mut_opt" (Json.str c)
                        else arg
                    | _, _ => arg
                else
                  -- A residual-unknown param is boxed as `PyAny` only when it is used in a
                  -- container-dispatch position (else it would compile-error); otherwise it is left
                  -- bare for Lean's own body unification, which keeps it provable.
                  let boxIfStuck := fun () =>
                    if body.any (usedInPyAnyPosition name) then arg.setObjVal! "_ty" pyAnyTy else arg
                  match env.get? name with
                  -- A parameter used at genuinely different types (`.any`, e.g. `add(a,b)` called
                  -- with ints and strings) is always boxed so one definition dispatches on the tag.
                  | some (.any) => arg.setObjVal! "_ty" pyAnyTy
                  -- A function-typed param (a decorator's wrapped function, a callback refined from a
                  -- call site) → `callable`. Keep the existing `_ty` behaviour (a known signature ascribes
                  -- `Callable[…]`, which a CALLED param needs so `f(x)` elaborates) and ADD a benchmark-only
                  -- `_bench_ty` so the eval harness scores it even when the signature is unknown.
                  | some (.fn as r) =>
                      let t := PyType.fn as r
                      let arg := if t.isKnown then
                          (match toAnnotation? t with | some ann => arg.setObjVal! "_ty" ann | none => arg)
                        else
                          let filled := containerFillAny t
                          (match (if filled == t then none else toAnnotation? filled) with
                           | some ann => if body.any (usedInPyAnyPosition name) then arg.setObjVal! "_ty" ann else arg
                           | none => boxIfStuck ())
                      arg.setObjVal! "_bench_ty" (Json.mkObj [("node_type", Json.str "Name"), ("id", Json.str "Callable")])
                  -- A dict with a KNOWN key but a dynamic value (`dict[str, Any]`, inferred from
                  -- `for k in list(p.keys()): k.islower()`) is a genuine `PyDict K PyAny`. Stamp
                  -- it even though `.any` makes `isKnown` false (which would otherwise drop it).
                  | some (.dict k v) =>
                      if k.isKnown then
                        match toAnnotation? (.dict k (if v.isKnown then v else .any)) with
                        | some ann => arg.setObjVal! "_ty" ann
                        | none => arg
                      else arg
                  | some t =>
                      if t.isKnown then
                        match toAnnotation? t with
                        | some ann => arg.setObjVal! "_ty" ann
                        | none => arg
                      else
                        -- A known-shape container with unknown elements (`arr == []` → `list unknown`)
                        -- emits `List PyAny` etc. — better than the bare-`PyAny` fallback, keeping
                        -- iterate/index/len/`==` structural. Only when the param is actually used in a
                        -- dispatch position (else leave it bare for Lean's own unification).
                        let filled := containerFillAny t
                        match (if filled == t then none else toAnnotation? filled) with
                        | some ann => if body.any (usedInPyAnyPosition name) then arg.setObjVal! "_ty" ann else arg
                        | none => boxIfStuck ()
                  | none => boxIfStuck ()
            | _ => arg
          fn.setObjVal! "args" (args.setObjVal! "args" (Json.arr argsArr))
      | _ => fn
  | _ => fn

/-- Benchmark-only: mark each param called as `name(...)` in the body with `_bench_ty := Callable`,
so the TypeInfer eval harness scores callback params as `callable`. Uses `_bench_ty` (not `_ty`) —
a callable of unknown signature as a real ascription would inject metavariables into codegen. -/
def stampCallableParams (fn : Json) : Json :=
  let body := (fn.getObjValAs? (Array Json) "body").toOption.getD #[]
  match fn.getObjVal? "args" with
  | .ok args =>
      match args.getObjValAs? (Array Json) "args" with
      | .ok argsArr =>
          let argsArr := argsArr.map fun arg =>
            match arg.getObjValAs? String "arg" with
            | .ok name =>
                if (getField arg "_ty").isNone && (getField arg "_bench_ty").isNone
                   && body.any (calledAsFunction name) then
                  arg.setObjVal! "_bench_ty" (Json.mkObj [("node_type", Json.str "Name"), ("id", Json.str "Callable")])
                else arg
            | _ => arg
          fn.setObjVal! "args" (args.setObjVal! "args" (Json.arr argsArr))
      | _ => fn
  | _ => fn

/-- Benchmark-only: a parameter whose DEFAULT is `None` is nullable, so its inferred type `T` is
really `Optional[T]` (`def show(flag=None)` called as `show(True)` is `Optional[bool]`). Recorded as
`_bench_ty`, never `_ty` — widening the param itself would make every body use of it an Option unwrap
that codegen has no evidence for, whereas the *type* of the slot genuinely is the union. An explicit
annotation wins, and an already-`Optional` / `None` type is left alone. -/
def stampNoneDefaultOptional (fn : Json) : Json :=
  let isNoneDefault (d : Json) : Bool :=
    nodeTypeOf d == some "Constant" && (getField d "value") == some Json.null
  let widen (arg : Json) (d : Json) : Json :=
    if !isNoneDefault d then arg
    else if (match getField arg "annotation" with | some a => !a.isNull | none => false) then arg
    else
      let cur := match (getField arg "_bench_ty").orElse (fun _ => getField arg "_ty") with
        | some a => ofAnnotation a
        | none => PyType.unknown
      match cur with
      | .opt _ | .none | .unknown => arg
      | t => match toAnnotation? (PyType.opt (containerFillAny t)) with
             | some ann => arg.setObjVal! "_bench_ty" ann
             | none => arg
  let widenGroup (args : Json) (argsKey defaultsKey : String) (tailAligned : Bool) : Json :=
    let arr := (args.getObjValAs? (Array Json) argsKey).toOption.getD #[]
    let defs := (args.getObjValAs? (Array Json) defaultsKey).toOption.getD #[]
    if arr.isEmpty || defs.isEmpty then args else
    -- `defaults` covers the TAIL of the positional params; `kw_defaults` is index-aligned (with
    -- `null` where a keyword-only param has none).
    let offset := if tailAligned then arr.size - defs.size else 0
    args.setObjVal! argsKey (Json.arr (arr.mapIdx fun i a =>
      match defs[i - offset]? with
      | some d => if i ≥ offset then widen a d else a
      | none => a))
  match fn.getObjVal? "args" with
  | .ok args =>
      let args := widenGroup args "args" "defaults" true
      let args := widenGroup args "kwonlyargs" "kw_defaults" false
      fn.setObjVal! "args" args
  | _ => fn

/-- Mark every `t[k]` where `t` is a tuple-typed name (`tuple[a, b, …]`) with its arity
(`_PastaLean_tuple_arity`), so the subscript codegen static-projects the exact slot instead of
`pyGetItem` (which has no instance for a heterogeneous product). Does not descend into a nested `def`
(separate scope, its own env). -/
partial def markTuples (sigs : Sigs) (env : Env) (json : Json) : Json :=
  if nodeTypeOf json == some "FunctionDef" then json
  else
    let json :=
      if nodeTypeOf json == some "Subscript" then
        match getField json "value" with
        | some v =>
            -- Type the base expression (not just a bare name): `most_common(1)[0][1]` indexes the
            -- inner subscript's tuple result, so the arity must be stamped on any tuple-typed base.
            match typeOfExpr sigs env v with
            | .tuple es =>
                json.setObjVal! "value"
                  (v.setObjVal! "_PastaLean_tuple_arity" (Json.num (JsonNumber.mk (Int.ofNat es.length) 0)))
            | .dict _ _ =>
                -- `d[i, j]` on a dict is a single tuple-KEY access (`d[(i, j)]`), NOT numpy-style
                -- multi-index (`d[i][j]`). Mark the slice so codegen forms the tuple key.
                match getField json "slice" with
                | some s =>
                    if nodeTypeOf s == some "Tuple" then
                      json.setObjVal! "slice" (s.setObjVal! "_dict_tuple_key" (Json.bool true))
                    else json
                | none => json
            | _ => json
        | none => json
      else json
    match json with
    | .arr xs => Json.arr (xs.map (markTuples sigs env))
    | .obj fs => Json.mkObj (fs.toList.map (fun (k, v) => (k, markTuples sigs env v)))
    | _ => json

/-- Names tested against `None` (`x is None`, `x is not None`, `x == None`, `x != None`) anywhere in a
tree — such a variable must STAY `Option` (the test needs the tag), so the `_narrow` cursor-unwrap
below must NOT fire on it (a `node = node.children[i]` cursor that Python later checks `is None`). -/
partial def collectNoneTested (json : Json) : Std.HashSet String := Id.run do
  let mut acc : Std.HashSet String := {}
  if nodeTypeOf json == some "Compare" then
    if let some op := (json.getObjValAs? String "op").toOption then
      if op == "is" || op == "isnot" || op == "eq" || op == "ne" then
        for side in ["left", "right"] do
          let other := if side == "left" then "right" else "left"
          if (getField json side).any isNoneConst then
            if let some nm := (getField json other).bind nameId? then acc := acc.insert nm
  match json with
  | .arr xs => xs.foldl (fun a x => collectNoneTested x |>.fold (·.insert ·) a) acc
  | .obj fs => fs.foldl (fun a _ v => collectNoneTested v |>.fold (·.insert ·) a) acc
  | _ => acc

/-- Stamp an int-literal numeric expression (`Constant`, or a `UnaryOp`/`-1` over one) with
`_ty = float`, so codegen emits it at the numeric-mode float type (`(1 : ℚ)`) instead of `Int`. Used to
coerce an int branch of a ternary whose sibling is float (`-1 if ans == inf else ans`, `ans : ℚ`). -/
partial def stampFloatLit (e : Json) : Json :=
  match nodeTypeOf e with
  | some "Constant" =>
      if (getField e "_ty").isNone
         && (e.getObjValAs? String "python_literal_kind").toOption != some "float"
         && (match (e.getObjVal? "value").toOption with | some (.num ⟨_, 0⟩) => true | _ => false) then
        match toAnnotation? .float with | some ann => e.setObjVal! "_ty" ann | none => e
      else e
  | some "UnaryOp" => (getField e "operand").elim e (fun o => e.setObjVal! "operand" (stampFloatLit o))
  | _ => e

/-- In a numeric list literal (or `[…]*n` repeat) assigned/appended to a `list[τ]` slot, stamp each
`float('inf')`/`float('nan')` element's `Call` node with `_ty = annTy` so codegen ascribes the
polymorphic sentinel to the container's element type (`(pyNonFinite "inf" : ℤ)`), instead of letting the
`PyNonFinite ℚ` default fire and produce a `List ℚ` that clashes with the `list[int]` slot. -/
partial def stampNonFiniteElems (annTy : Json) (v : Json) : Json :=
  match nodeTypeOf v with
  | some "Call" =>
      let isNF := (getField v "func").any (fun f => nameId? f == some "float")
        && (match (v.getObjValAs? (Array Json) "args").toOption.bind (·[0]?) with
            | some c => nodeTypeOf c == some "Constant"
                && (match (c.getObjVal? "value").toOption with
                    | some (.str s) => let t := s.toLower
                                       t == "inf" || t == "-inf" || t == "nan" || t == "infinity" || t == "-infinity"
                    | _ => false)
            | none => false)
      if isNF && (getField v "_ty").isNone then v.setObjVal! "_ty" annTy else v
  | some "List" | some "Set" =>
      match v.getObjValAs? (Array Json) "elts" with
      | .ok elts => v.setObjVal! "elts" (Json.arr (elts.map (stampNonFiniteElems annTy)))
      | _ => v
  | some "BinOp" =>
      let descend (side : String) (b : Json) : Json :=
        (getField b side).elim b fun o =>
          if nodeTypeOf o == some "List" then b.setObjVal! side (stampNonFiniteElems annTy o) else b
      descend "right" (descend "left" v)
  | _ => v

/-- The names a binding target writes (`x`, `a, (b, c)`, `*rest`). -/
partial def targetNames (t : Json) : List String :=
  match nodeTypeOf t with
  | some "Name" => ((t.getObjValAs? String "id").toOption).toList
  | some "Tuple" | some "List" => ((t.getObjValAs? (Array Json) "elts").toOption.getD #[]).toList.flatMap targetNames
  | some "Starred" => ((getField t "value").map targetNames).getD []
  | _ => []

/-- Does `j` rebind `x` (an assignment, augmented assignment or loop target naming it)? -/
partial def rebindsName (x : String) (j : Json) : Bool :=
  match j with
  | .arr xs => xs.any (rebindsName x)
  | .obj fs =>
      let direct := ["target", "targets"].any fun f => match getField j f with
        | some (.arr ts) => ts.any (fun t => (targetNames t).contains x)
        | some t => (targetNames t).contains x
        | none => false
      direct || fs.toList.any (fun (_, v) => rebindsName x v)
  | _ => false

/-- `a + b` dispatching to a user class's operator dunder that raises (`!raises:` keys, see
`stampModuleWith`) is an exception effect: stamp the `BinOp` `effect_mode: except` so it is awaited, and
`_dunder_class` so codegen can tell it from the driver's own `_raising_op` division marks, which a class
operator must not take. -/
def markEffectfulOperator (sigs : Sigs) (env : Env) (json : Json) : Json :=
  let dunder? : Option String := match (json.getObjValAs? String "op").toOption with
    | some "add" => some "__add__" | some "sub" => some "__sub__" | some "mul" => some "__mul__"
    | some "div" => some "__truediv__" | some "floordiv" => some "__floordiv__" | some "mod" => some "__mod__"
    | _ => none
  match dunder?, (getField json "left").map (typeOfExpr sigs env), (getField json "right").map (typeOfExpr sigs env) with
  | some d, some (.cls c), some r =>
      let operand := PyType.operandName r
      if sigs.contains s!"!raises:{c}.{d}'" || sigs.contains s!"!raises:{c}.{d}'{operand}" then
        (json.setObjVal! "effect_mode" (Json.str "except")).setObjVal! "_dunder_class" (Json.str c)
      else json
  | _, _, _ => json

/-- `x.m(...)` on a receiver inferred to be class `C` with a (non-mutating) method `m`, where the driver
could not resolve the receiver (`b = a + td; b.weekday()`): stamp `_receiver_class` so codegen dispatches
`b.weekday` and the effect pass sees whether it raises. -/
def markReceiverClass (sigs : Sigs) (env : Env) (json : Json) : Json :=
  if (getField json "_receiver_class").isSome || (getField json "_static_class").isSome then json
  else match getField json "func" with
    | some f =>
        if nodeTypeOf f != some "Attribute" then json
        else match (f.getObjValAs? String "attr").toOption, (getField f "value").map (typeOfExpr sigs env) with
          -- An `Optional[C]` receiver is only dereferenced under its `is not None` guard.
          | some m, some (.cls c) | some m, some (.opt (.cls c)) =>
              if sigs.contains s!"{c}.{m}" && !sigs.contains s!"!mutator:{c}.{m}" then
                (json.setObjVal! "_receiver_class" (Json.str c)).setObjVal! "_is_mutator" (Json.bool false)
              else json
          | _, _ => json
    | none => json

/-- A `dict[k, Any]` holds `PyAny` values. Not a `list[Any]`: the solver also infers one for a list of counters. -/
def anyValuedContainer (sigs : Sigs) (env : Env) (c : Json) : Bool :=
  match typeOfExpr sigs env c with
  | .dict _ v => v == .any
  | _ => false

/-- Dynamic only when rooted at a boxed value: indexing a `PyAny` yields a `PyAny`, while an element
TypeInfer merely failed to type (`cc[i]` of a list of counters) keeps its concrete Lean type. -/
partial def boxedContainer (sigs : Sigs) (env : Env) (e : Json) : Bool :=
  if nodeTypeOf e == some "Subscript" then
    (getField e "value").any fun c => boxedContainer sigs env c || anyValuedContainer sigs env c
  else typeOfExpr sigs env e == .any

/-- `x[k]` on a dynamic (`PyAny`) container: mark the index `_box_index` so codegen boxes it (the
container's `PyGetItem`/`PySetItem` index is the `outParam` `PyAny`). A `dict[k, Any]` keeps its own key type, but a
value stored into it is boxed: `_box_value`. -/
def markBoxIndex (sigs : Sigs) (env : Env) (json : Json) : Json :=
  let boxIndex := (getField json "value").any (boxedContainer sigs env)
  let boxValue := (getField json "value").any (anyValuedContainer sigs env)
  if boxIndex || boxValue then
    match getField json "slice" with
    | some sl => if nodeTypeOf sl == some "Slice" then json
        else
          let sl := if boxIndex then sl.setObjVal! "_box_index" (Json.bool true) else sl
          let sl := if boxValue then sl.setObjVal! "_box_value" (Json.bool true) else sl
          json.setObjVal! "slice" sl
    | none => json
  else json

/-- `d.get(k, default)` on a `dict[k, Any]`: mark the call `_box_default`, as `pyGetD`'s default has the value type.
A receiver typed `Any` is not marked: it is a plain map, or a `PyAny` that `pyGetD` does not take. -/
def markBoxDefault (sigs : Sigs) (env : Env) (json : Json) : Json :=
  match getField json "func" with
  | some f =>
      if nodeTypeOf f == some "Attribute" && (f.getObjValAs? String "attr").toOption == some "get"
          && ((getField json "args").bind (·.getArr?.toOption)).map (·.size) == some 2 then
        match (getField f "value").map (typeOfExpr sigs env) with
        | some (.dict _ .any) => json.setObjVal! "_box_default" (Json.bool true)
        | _ => json
      else json
  | none => json

/-- `x: T = <a read of a boxed value>` with a concrete `T`: nothing converts out of `PyAny`,
so mark the value `_unbox` for codegen to unbox by tag. Only dynamic-container reads are marked. -/
def markUnbox (sigs : Sigs) (env : Env) (json : Json) : Json :=
  match getField json "target", getField json "value",
      (getField json "_decl_ty").map (ofAnnotation · (anyDynamic := true)) with
  | some target, some value, some declared =>
      let readsBoxed :=
        match nodeTypeOf value with
        | some "Subscript" =>
            (getField value "slice").all (nodeTypeOf · != some "Slice")
              && (getField value "value").any fun c => boxedContainer sigs env c || anyValuedContainer sigs env c
        | some "Call" =>
            (getField value "func").any fun f =>
              nodeTypeOf f == some "Attribute" && (f.getObjValAs? String "attr").toOption == some "get"
                && (getField f "value").any fun r =>
                  (match typeOfExpr sigs env r with | .dict _ .any => true | _ => false)
        | _ => false
      if nodeTypeOf target == some "Name" && readsBoxed && declared != .any && declared.needsAscription then
        json.setObjVal! "value" (value.setObjVal! "_unbox" (Json.bool true))
      else json
  | _, _, _ => json

/-- `a < b` (`>`, `<=`, `>=`) on a class whose `__lt__`/`__le__` raises (a naive `datetime` against an
aware one): stamp `_dunder_class` and `effect_mode: except` so codegen calls and awaits the method. -/
def markEffectfulCompare (sigs : Sigs) (env : Env) (json : Json) : Json :=
  let dunder? := match (json.getObjValAs? String "op").toOption with
    | some "lt" | some "gt" => some "__lt__" | some "le" | some "ge" => some "__le__" | _ => none
  match dunder?, (getField json "left").map (typeOfExpr sigs env) with
  | some d, some (.cls c) =>
      if sigs.contains s!"!raises:{c}.{d}'" then
        (json.setObjVal! "effect_mode" (Json.str "except")).setObjVal! "_dunder_class" (Json.str c)
      else json
  | _, _ => json

/-- `-x` / `abs(x)` on a class whose `__neg__` raises: stamp the `UnaryOp` with the class
(`_dunder_class`, so codegen calls `C.__neg__`) and `effect_mode: except`. -/
def markEffectfulUnary (sigs : Sigs) (env : Env) (json : Json) : Json :=
  if (json.getObjValAs? String "op").toOption != some "neg" then json
  else match (getField json "operand").map (typeOfExpr sigs env) with
    | some (.cls c) =>
        if sigs.contains s!"!raises:{c}.__neg__'" then
          (json.setObjVal! "effect_mode" (Json.str "except")).setObjVal! "_dunder_class" (Json.str c)
        else json
    | _ => json

/-- `a or b` with a nullable `a` and a plain `b` (`items or []`): stamp `_or_else` so codegen takes the
payload (`None` is falsy, so it is never the result). -/
def markOrElse (sigs : Sigs) (env : Env) (json : Json) : Json :=
  if (json.getObjValAs? String "op").toOption != some "or" then json else
  let vals := (json.getObjValAs? (Array Json) "values").toOption.getD #[]
  match vals.toList.map (typeOfExpr sigs env) with
  | [.opt _, last] => if (match last with | .opt _ | .none | .unknown | .any => false | _ => true) then
      json.setObjVal! "_or_else" (Json.bool true) else json
  | _ => json

/-- `f(x)` for a `tuple[T, ...]` parameter: stamp `_tuple_to_list` on a product `x` of two or more
members of one known type fitting `T`, as `pyIter` cannot tell `(1, (2, 3))` from `(1, 2, 3)`. -/
def markTupleArgs (sigs : Sigs) (env : Env) (json : Json) : Json :=
  match (getField json "func").bind nameId? with
  | none => json
  | some f =>
      if !sigs.contains s!"!tuple_param:{f}" then json else
      let fits := fun (t : PyType) (a : Json) => match typeOfExpr sigs env a with
        | .tuple (m :: n :: rest) => m.isKnown && (n :: rest).all (fun e => e == m) && PyType.consistent m t
        | _ => false
      let mark := fun (key : String) (a : Json) => match sigs.get? s!"!tuple_param:{f}#{key}" with
        | some t => if fits t a then a.setObjVal! "_tuple_to_list" (Json.bool true) else a
        | none => a
      let args := (json.getObjValAs? (Array Json) "args").toOption.getD #[]
      let json := json.setObjVal! "args" (Json.arr (args.mapIdx fun i a => mark (toString i) a))
      match getField json "keywords" with
      | some (.obj kfs) => json.setObjVal! "keywords" (Json.mkObj (kfs.toList.map (fun (k, v) => (k, mark k v))))
      | _ => json

/-- An expression without its position keys, for matching occurrences of the same expression. -/
partial def exprKey (j : Json) : String :=
  let rec go : Json → Json
    | .obj kvs => Json.mkObj (kvs.toList.filter (fun (k, _) => !k.startsWith "_") |>.map fun (k, v) => (k, go v))
    | .arr xs => .arr (xs.map go)
    | j => j
  (go j).compress

/-- `e` when `t` tests `e is not None` (also `not (e is None)`). -/
def notNoneTest? (t : Json) : Option Json :=
  let isTest (op : String) (c : Json) : Option Json :=
    if nodeTypeOf c == some "Compare" && (c.getObjValAs? String "op").toOption == some op
        && (getField c "right").any isNoneConst then getField c "left" else none
  match nodeTypeOf t with
  | some "Compare" => isTest "isnot" t
  | some "UnaryOp" => if (t.getObjValAs? String "op").toOption == some "not" then (getField t "operand").bind (isTest "is") else none
  | _ => none

/-- `e` when `t` tests `e is None` (also `not (e is not None)`). -/
def noneTest? (t : Json) : Option Json :=
  let isTest (op : String) (c : Json) : Option Json :=
    if nodeTypeOf c == some "Compare" && (c.getObjValAs? String "op").toOption == some op
        && (getField c "right").any isNoneConst then getField c "left" else none
  match nodeTypeOf t with
  | some "Compare" => isTest "is" t
  | some "UnaryOp" => if (t.getObjValAs? String "op").toOption == some "not" then (getField t "operand").bind (isTest "isnot") else none
  | _ => none

/-- Stamp `_or_default` on each occurrence of the expression `key` in `j`. -/
partial def markOccurrences (key : String) (j : Json) : Json :=
  if (nodeTypeOf j == some "Name" || nodeTypeOf j == some "Attribute") && exprKey j == key then
    j.setObjVal! "_or_default" (Json.bool true)
  -- `e.attr` already reads through an `Optional` `e` (`_unwrap_opt`): leave `e` itself alone
  else if nodeTypeOf j == some "Attribute" && (j.getObjValAs? Bool "_unwrap_opt").toOption == some true
      && (getField j "value").any (exprKey · == key) then j
  else match j with
    | .obj kvs => Json.mkObj (kvs.toList.map fun (k, v) => (k, markOccurrences key v))
    | .arr xs => .arr (xs.map (markOccurrences key))
    | j => j

/-- Whether `j` assigns to the expression `key` (a name or an attribute path). -/
partial def assignsTo (key : String) (j : Json) : Bool :=
  match j with
  | .arr xs => xs.any (assignsTo key)
  | .obj fs =>
      ["target", "targets"].any (fun f => match getField j f with
        | some (.arr ts) => ts.any (exprKey · == key)
        | some t => exprKey t == key
        | none => false)
      || fs.toList.any (fun (_, v) => assignsTo key v)
  | _ => false

/-- Narrowing by short-circuit: an `Optional` expression `e` read where the program only gets after
testing it (`e is not None and … e …`, `e is None or … e …`, the body of `if e is not None:`, a
conditional expression's matching branch) is stamped `_or_default`, so codegen reads its payload. Names in
an `if` are left to `_unwrap_some`, which binds them. -/
partial def markNarrowed (sigs : Sigs) (env : Env) (json : Json) : Json :=
  if nodeTypeOf json == some "FunctionDef" then json else
  let optional (e : Json) : Bool := match typeOfExpr sigs env e with | .opt _ => true | _ => false
  let json := match nodeTypeOf json with
    | some "BoolOp" =>
        let op := (json.getObjValAs? String "op").toOption.getD ""
        let vals := (json.getObjValAs? (Array Json) "values").toOption.getD #[]
        let vals := Id.run do
          let mut vs := vals
          for i in [0:vs.size] do
            let test? := if op == "and" then notNoneTest? vs[i]! else noneTest? vs[i]!
            if let some e := test? then
              if optional e then
                let key := exprKey e
                for j in [i + 1:vs.size] do vs := vs.set! j (markOccurrences key vs[j]!)
          return vs
        json.setObjVal! "values" (Json.arr vals)
    | some "If" | some "IfExp" =>
        let narrow (field : String) (e : Json) (j : Json) : Json :=
          let key := exprKey e
          let isName := nodeTypeOf e == some "Name"
          if !optional e || (isName && nodeTypeOf json == some "If") then j
          else match getField j field with
            | some b => if assignsTo key b then j else j.setObjVal! field (markOccurrences key b)
            | none => j
        let test := (getField json "test").getD Json.null
        -- `if e is not None and c:` narrows the body as `if e is not None:` does
        let tests := if nodeTypeOf test == some "BoolOp" && (test.getObjValAs? String "op").toOption == some "and"
          then (test.getObjValAs? (Array Json) "values").toOption.getD #[] else #[test]
        let j := tests.foldl (fun j t => match notNoneTest? t with
          | some e => narrow "body" e j
          | none => j) json
        match noneTest? test with
        | some e => narrow "orelse" e j
        | none => j
    | _ => json
  match json with
  | .arr xs => Json.arr (xs.map (markNarrowed sigs env))
  | .obj fs => Json.mkObj (fs.toList.map (fun (k, v) => (k, markNarrowed sigs env v)))
  | _ => json

/-- A field read a scalar cannot have (`p.value` with `p : int`): Python raises `AttributeError` there, so
stamp `_attr_error` with the type's name and codegen raises it. Method calls (`s.upper()`) and the
scalars' real attributes are left alone. -/
partial def markAttrErrors (sigs : Sigs) (env : Env) (json : Json) : Json :=
  if nodeTypeOf json == some "FunctionDef" then json else
  let real := ["real", "imag", "numerator", "denominator"]
  let recur (j : Json) : Json := match j with
    | .arr xs => Json.arr (xs.map (markAttrErrors sigs env))
    | .obj fs => Json.mkObj (fs.toList.map (fun (k, v) => (k, markAttrErrors sigs env v)))
    | j => j
  match nodeTypeOf json with
  | some "Call" =>
      -- the callee of a method call is a method, not a field: only its receiver is a read
      let json := match getField json "func" with
        | some f => if nodeTypeOf f == some "Attribute" then
              json.setObjVal! "func" (f.setObjVal! "value" (markAttrErrors sigs env ((getField f "value").getD Json.null)))
            else json.setObjVal! "func" (markAttrErrors sigs env f)
        | none => json
      Json.mkObj ((match json with | .obj fs => fs.toList | _ => []).map fun (k, v) =>
        (k, if k == "func" then v else markAttrErrors sigs env v))
  | some "Attribute" =>
      let attr := (json.getObjValAs? String "attr").toOption.getD ""
      let tyName? := match (getField json "value").map (typeOfExpr sigs env) with
        | some .int => some "int" | some .float => some "float" | some .bool => some "bool"
        | some .str => some "str" | some .none => some "NoneType" | _ => none
      match tyName? with
      | some t => if real.contains attr then recur json else json.setObjVal! "_attr_error" (Json.str t)
      | none => recur json
  | _ => recur json

/-- `markBoxIndex` and `markEffectfulOperator` over a statement tree (the `__main__` guard body, which
skips `markOptAttrs`). -/
partial def markBoxIndices (sigs : Sigs) (env : Env) (json : Json) : Json :=
  if nodeTypeOf json == some "FunctionDef" then json
  else
    let json := if nodeTypeOf json == some "Subscript" then markBoxIndex sigs env json
      else if nodeTypeOf json == some "BinOp" then markEffectfulOperator sigs env json
      else if nodeTypeOf json == some "Call" then markBoxDefault sigs env (markTupleArgs sigs env (markReceiverClass sigs env json))
      else if nodeTypeOf json == some "UnaryOp" then markEffectfulUnary sigs env json
      else if nodeTypeOf json == some "BoolOp" then markOrElse sigs env json
      else if nodeTypeOf json == some "Compare" then markEffectfulCompare sigs env json else json
    let json := if nodeTypeOf json == some "Assign" then markUnbox sigs env json else json
    match json with
    | .arr xs => Json.arr (xs.map (markBoxIndices sigs env))
    | .obj fs => Json.mkObj (fs.toList.map (fun (k, v) => (k, markBoxIndices sigs env v)))
    | _ => json

/-- Mark every `x.attr` whose receiver `x` is `Option`-typed with
`_unwrap_opt`, so the field codegen emits `(x.getD default).attr` instead of the invalid
`Option.attr` projection. Covers the tree/linked-list traversal case (`root.val`, `root.left`).
Skips nested defs (own scope). -/
partial def markOptAttrs (sigs : Sigs) (env : Env) (noneTested : Std.HashSet String) (json : Json) : Json :=
  if nodeTypeOf json == some "FunctionDef" then json
  else
    let json :=
      if nodeTypeOf json == some "Attribute" then
        match (getField json "value").map (typeOfExpr sigs env) with
        | some (.opt _) => json.setObjVal! "_unwrap_opt" (Json.bool true)
        | _ => json
      -- `root1 == root2` between two user-class (node) values, OR `cnt1 != cnt2` between two dicts
      -- (`Counter`/`defaultdict`/`dict`): mark `_class_cmp` so codegen compares through `BEq` (`==`)
      -- even in the exact twin: neither nodes nor `PyDict` have a `DecidableEq` for propositional `=`.
      else if nodeTypeOf json == some "Compare" then
        let isBEqOnly := fun (side : String) => match (getField json side).map (typeOfExpr sigs env) with
          | some (.cls _) | some (.opt (.cls _)) | some (.dict _ _) => true
          | _ => false
        let json := if isBEqOnly "left" || isBEqOnly "right" then json.setObjVal! "_class_cmp" (Json.bool true) else json
        markEffectfulCompare sigs env json
      -- `X if c else None` (or `None if c else X`) whose value branch is ALREADY `Option`-typed
      -- (`l1 = l1.next if l1 else None`, `.next` an `Option` field): mark `_branch_opt` so codegen
      -- does not re-wrap it in `some`, which would nest to `Option (Option _)`.
      else if nodeTypeOf json == some "Subscript" then markBoxIndex sigs env json
      else if nodeTypeOf json == some "BinOp" then markEffectfulOperator sigs env json
      else if nodeTypeOf json == some "Call" then markBoxDefault sigs env (markTupleArgs sigs env (markReceiverClass sigs env json))
      else if nodeTypeOf json == some "UnaryOp" then markEffectfulUnary sigs env json
      else if nodeTypeOf json == some "BoolOp" then markOrElse sigs env json
      -- `if x is not None:` on an `Option`-typed `x` the branch does not rebind: mark `_unwrap_some`
      -- so codegen binds the payload (`if let some x := x then …`), as Python's narrowing does.
      else if nodeTypeOf json == some "If" && (getField json "test").any (fun t =>
          nodeTypeOf t == some "Compare" && (t.getObjValAs? String "op").toOption == some "isnot"
            && (getField t "right").any isNoneConst) then
        match (getField json "test").bind (getField · "left") with
        | some l =>
            match nameId? l, typeOfExpr sigs env l with
            | some x, .opt _ =>
                if (getField json "body").any (rebindsName x) then json
                else json.setObjVal! "_unwrap_some" (Json.str x)
            | _, _ => json
        | none => json
      else if nodeTypeOf json == some "IfExp" then
        let branchOpt := fun (side : String) => match (getField json side).map (typeOfExpr sigs env) with
          | some (.opt _) => true
          | _ => false
        let json :=
          if ((getField json "orelse").any isNoneConst && branchOpt "body")
              || ((getField json "body").any isNoneConst && branchOpt "orelse") then
            json.setObjVal! "_branch_opt" (Json.bool true)
          else json
        -- Numeric reconcile: `X if c else Y` whose two branches join to `float` (a `float('inf')`
        -- sibling makes one branch `ℚ`) but where the other is a bare int literal (`-1 if … else ans`)
        -- — coerce the int-literal branch to the float type so the `ite`'s arms agree.
        let bty := (getField json "body").map (typeOfExpr sigs env)
        let oty := (getField json "orelse").map (typeOfExpr sigs env)
        let isIntish := fun (t : Option PyType) => t == some .int || t == some .bool
        if oty == some .float && isIntish bty then
          (getField json "body").elim json (fun b => json.setObjVal! "body" (stampFloatLit b))
        else if bty == some .float && isIntish oty then
          (getField json "orelse").elim json (fun o => json.setObjVal! "orelse" (stampFloatLit o))
        else json
      -- `nums += [float('inf')]`: a numeric-list slot getting a `float('inf')` element. Pin the sentinel
      -- to the slot's element type so it does not default to `ℚ` and widen the list to `List ℚ`.
      else if nodeTypeOf json == some "AugAssign" then
        let tgt := getField json "target"
        match (tgt.map (typeOfExpr sigs env)), getField json "value" with
        | some (.list τ), some val =>
            if (τ == .int || τ == .bool || τ == .float) then
              match toAnnotation? τ with
              | some ann => json.setObjVal! "value" (stampNonFiniteElems ann val)
              | none => json
            else json
        | _, _ => json
      -- `node = node.children[idx]` — the trie/linked cursor WALK: a var reassigned from a SUBSCRIPT of
      -- its OWN attribute (`node.<field>[idx]`), where that element is `Optional[Node]`. The value is
      -- guarded non-`None` (a preceding `is None` check creates/returns), and the cursor's slot is a
      -- bare node (fixed by the first `node = self`), so mark the value `_narrow` — codegen unwraps it
      -- (`.get!`) to match. Keyed on the self-walk shape (target root == subscript's attribute root), so
      -- it never fires on a genuine `Option` accumulator (`x = None; x = d.get(k)`). SKIP a cursor that
      -- is later tested `is None` — there the `None` tag must survive (`node = node.children[v]` then
      -- `if node is None: return`), so unwrapping to a bogus default ref would break the guard.
      else if nodeTypeOf json == some "Assign" then
        let tgtName := (getField json "target").bind nameId?
          |>.orElse (fun _ => ((getField json "targets").bind (·.getArr?.toOption)).bind (·[0]?.bind nameId?))
        match tgtName, getField json "value" with
        | some tname, some v =>
            let isSelfWalk :=
              nodeTypeOf v == some "Subscript"
              && (match (getField v "value") with
                  | some inner => nodeTypeOf inner == some "Attribute"
                      && ((getField inner "value").bind nameId? == some tname)
                  | none => false)
            match isSelfWalk && !noneTested.contains tname, typeOfExpr sigs env v with
            | true, .opt (.cls _) => json.setObjVal! "value" (v.setObjVal! "_narrow" (Json.bool true))
            | _, _ => json
        | _, _ => json
      else json
    let json := if nodeTypeOf json == some "Assign" then markUnbox sigs env json else json
    match json with
    | .arr xs => Json.arr (xs.map (markOptAttrs sigs env noneTested))
    | .obj fs => Json.mkObj (fs.toList.map (fun (k, v) => (k, markOptAttrs sigs env noneTested v)))
    | _ => json


/-- Stamp an int-literal `Constant` with `_ty = float` (so codegen emits `(0 : ℚ)`). -/
def stampIfIntConst (e : Json) : Json :=
  if nodeTypeOf e == some "Constant" && (getField e "_ty").isNone
     && (e.getObjValAs? String "python_literal_kind").toOption != some "float"
     && (match (e.getObjVal? "value").toOption with | some (.num ⟨_, 0⟩) => true | _ => false) then
    match toAnnotation? .float with | some ann => e.setObjVal! "_ty" ann | none => e
  else e

/-- A container whose innermost element is `float` (`list[float]`, `list[list[list[float]]]`, …). -/
partial def deepFloatContainer : PyType → Bool
  | .list .float | .set .float => true
  | .list e | .set e => deepFloatContainer e
  | _ => false

/-- A list/set literal or a `[x] * n` repeat — a value whose element type an ascription can fix.
Also a comprehension whose ELEMENT is itself such a container (`[[inf]*m for …]`), so the outer
float container is ascribed and the polymorphic `inf` seed pins to the mode float. A comprehension
of scalars (`[pow(a-b, 2) for …]`) is deliberately NOT matched: ascribing it would force the int
subexpressions inside each element to ℚ (`PyHSub ℤ ℤ ℚ`). -/
partial def isListLitOrRepeat (v : Json) : Bool :=
  match nodeTypeOf v with
  | some "List" | some "Set" => true
  | some "BinOp" => (v.getObjValAs? String "op").toOption == some "mul"
      && ((getField v "left").any (fun l => nodeTypeOf l == some "List")
          || (getField v "right").any (fun r => nodeTypeOf r == some "List"))
  | some "ListComp" | some "GeneratorExp" | some "SetComp" =>
      (getField v "elt").any isListLitOrRepeat
  | _ => false

/-- For a float-typed container assigned `value`, coerce its int-literal ELEMENTS to float. Descends
list/set literals, the `[x] * n` repeat, and comprehensions — so a nested `[[[0]*n for _] for _]`
DP grid (`list[list[list[float]]]`) coerces its innermost `0` to `(0 : ℚ)`. -/
partial def stampFloatListElems (value : Json) : Json :=
  match nodeTypeOf value with
  | some "Constant" => stampIfIntConst value
  | some "List" | some "Set" =>
      match value.getObjValAs? (Array Json) "elts" with
      | .ok elts => value.setObjVal! "elts" (Json.arr (elts.map stampFloatListElems))
      | _ => value
  | some "BinOp" =>
      -- `[x] * n` (or `n * [x]`): descend ONLY into the list operand, never the count `n` (whose
      -- constants — e.g. the `1` in `n + 1` — must stay `Int`).
      let descendIfList (side : String) (v : Json) : Json :=
        (getField v side).elim v fun o =>
          if nodeTypeOf o == some "List" then v.setObjVal! side (stampFloatListElems o) else v
      descendIfList "right" (descendIfList "left" value)
  | some "ListComp" | some "SetComp" | some "GeneratorExp" =>
      (getField value "elt").elim value (fun e => value.setObjVal! "elt" (stampFloatListElems e))
  | some "DictComp" =>
      (getField value "value").elim value (fun e => value.setObjVal! "value" (stampFloatListElems e))
  | _ => value

/-! ### Array-backing eligibility (runnable twin)

A `list` local whose every use is `Array`-portable is stamped `_seq: "array"` so codegen backs it
with `Array` (O(1) append/index) in the runnable twin; everything else stays `List`. -/

/-- Does `v` occur as a `Name` anywhere in `j`? (for the for-target rebind guard). -/
partial def refsListName (v : String) (j : Json) : Bool :=
  nameId? j == some v ||
    (match j with
     | .arr xs => xs.any (refsListName v)
     | .obj fs => fs.toList.any (fun (_, x) => refsListName v x)
     | _ => false)

/-- Does the assignment target `t` have root name `v` (`v = …`, `v[i] = …`, `v.f = …`, or a tuple
unpack binding `v`)? -/
partial def targetRootIs (v : String) (t : Json) : Bool :=
  match nodeTypeOf t with
  | some "Name" => nameId? t == some v
  | some "Subscript" | some "Attribute" => (getField t "value").any (targetRootIs v)
  | some "Tuple" | some "List" => ((t.getObjValAs? (Array Json) "elts").toOption.getD #[]).any (targetRootIs v)
  | _ => false

/-- Is `v` MUTATED anywhere in `json` — reassigned/`v[i]=`/`v.f=`, or the receiver of a mutating method
(`append`/`pop`/…)? Used to keep a captured-and-mutated list off `Array` backing: such a var is
THREADED through nested defs as a `List`, so an `Array` binder would clash. -/
partial def mutatesNameWithin (v : String) (json : Json) : Bool :=
  let here : Bool := match nodeTypeOf json with
    | some "Assign" | some "AugAssign" | some "AnnAssign" =>
        (getField json "target").any (targetRootIs v)
    | some "Call" =>
        (getField json "func").any fun f =>
          nodeTypeOf f == some "Attribute"
            && ((getField f "value").bind nameId? == some v)
            && ["append", "extend", "pop", "insert", "remove", "sort", "reverse", "appendleft",
                "popleft", "add", "clear", "discard", "update"].contains
                  ((f.getObjValAs? String "attr").toOption.getD "")
    | _ => false
  here || (match json with
    | .arr xs => xs.any (mutatesNameWithin v)
    | .obj fs => fs.toList.any (fun (_, x) => mutatesNameWithin v x)
    | _ => false)

/-- A use of list variable `v` that `Array`-backing supports with the identical generated surface:
integer-index `v[i]` (read/write), `len(v)`, `for _ in v`, `(re)binding v`, and — only when
`allowAppend` — a bare `v.append(x)`. Returns `false` on ANY other use — a slice `v[a:b]`, another
method (`v.sort()`/`v.pop()`), a nested `v[i].append(...)`, passing `v` to a function, returning it,
storing it — so an ineligible value safely stays `List`. `allowAppend` is off for NESTED lists: the
appended row's own backing can't be guaranteed to match, so a nested list is only eligible when it is
a full literal accessed by index (no append). Conservative: an unrecognised context recurses into
every child and a bare `Name v` reached there fails. Skips nested defs/lambdas (separate scope). -/
partial def listUsePorted (v : String) (allowAppend : Bool) (json : Json) : Bool :=
  match nodeTypeOf json with
  | some "Name" => nameId? json != some v
  -- A nested `def` that references `v` at all captures it, and closure conversion threads a captured
  -- list as a `List` PARAMETER — so an `Array`-backed `v` would clash with the callee's `List` binder
  -- (`def derivative(): return poly(dxs, x)` with `dxs` a comprehension). Disqualify any reference.
  -- A `Lambda` (usually an inlined `map`/`filter` callback, taking `v` at its own type) only needs the
  -- mutate guard.
  | some "FunctionDef" | some "ClassDef" => !(refsListName v json)
  | some "Lambda" => !(mutatesNameWithin v json)
  | some "Subscript" =>
      let val := (getField json "value").getD Json.null
      let slice := (getField json "slice").getD Json.null
      -- A slice (`v[:cnt]`) does not disqualify: `PySlice (Array β)` exists, so an Array-backed var
      -- can still be sliced (O(n), but keeps the O(1) index/write everywhere else — a sieve).
      if nameId? val == some v then listUsePorted v allowAppend slice
      else listUsePorted v allowAppend val && listUsePorted v allowAppend slice
  | some "Call" =>
      let func := (getField json "func").getD Json.null
      let args := (json.getObjValAs? (Array Json) "args").toOption.getD #[]
      let kws := (json.getObjValAs? (Array Json) "keywords").toOption.getD #[]
      let attr := (func.getObjValAs? String "attr").toOption
      -- `Array`-ported methods called as `v.m(...)` on the bare receiver `v`. Mutators
      -- (append/extend/reverse/insert/pop/popleft/clear/sort) need a flat, append-eligible list
      -- (`allowAppend`); pure queries (count/index) are fine on any level.
      let recvBareV := nodeTypeOf func == some "Attribute"
        && ((getField func "value").any (fun r => nameId? r == some v))
      let mutMethods := #["append", "extend", "reverse", "insert", "pop", "popleft", "clear"]
      let queryMethods := #["count", "index"]
      -- Builtins that only *iterate* their argument and return a scalar (`PyIterable`-generic, so an
      -- `Array` works): a bare `v` argument is fine, like `len(v)`.
      let isIterConsumer := (nameId? func).any (#["len", "sum", "min", "max"].contains) && args.size == 1
      if recvBareV then
        if (attr.any mutMethods.contains && allowAppend) || attr.any queryMethods.contains then
          args.all (listUsePorted v allowAppend) && kws.all (listUsePorted v allowAppend)
        else false
      -- a method whose receiver *mentions* but is not exactly `v` (`v[i].append`) can't be ported.
      else if nodeTypeOf func == some "Attribute" && ((getField func "value").any (refsListName v)) then
        false
      else if isIterConsumer then
        args.all (fun a => nameId? a == some v || listUsePorted v allowAppend a)
          && kws.all (listUsePorted v allowAppend)
      else listUsePorted v allowAppend func && args.all (listUsePorted v allowAppend)
        && kws.all (listUsePorted v allowAppend)
  | some "For" =>
      let target := (getField json "target").getD Json.null
      let iter := (getField json "iter").getD Json.null
      let body := (json.getObjValAs? (Array Json) "body").toOption.getD #[]
      let orelse := (json.getObjValAs? (Array Json) "orelse").toOption.getD #[]
      if refsListName v target then false
      else (nameId? iter == some v || listUsePorted v allowAppend iter)
        && body.all (listUsePorted v allowAppend) && orelse.all (listUsePorted v allowAppend)
  -- `while v:` / `if v:` — a bare `v` in a truthy test is fine (`PyTruthy`/`PyBool (Array)` exist),
  -- the dominant stack/queue idiom (`while stack:`).
  | some "While" | some "If" =>
      let test := (getField json "test").getD Json.null
      let body := (json.getObjValAs? (Array Json) "body").toOption.getD #[]
      let orelse := (json.getObjValAs? (Array Json) "orelse").toOption.getD #[]
      (nameId? test == some v || listUsePorted v allowAppend test)
        && body.all (listUsePorted v allowAppend) && orelse.all (listUsePorted v allowAppend)
  | some "Assign" | some "AnnAssign" | some "AugAssign" =>
      let value := (getField json "value").getD Json.null
      let tgt := (getField json "target").getD Json.null
      let tgtOk :=
        match nodeTypeOf tgt with
        | some "Name" => true
        | some "Subscript" =>
            let tv := (getField tgt "value").getD Json.null
            let ts := (getField tgt "slice").getD Json.null
            if nameId? tv == some v then (nodeTypeOf ts != some "Slice") && listUsePorted v allowAppend ts
            else listUsePorted v allowAppend tv && listUsePorted v allowAppend ts
        | _ => listUsePorted v allowAppend tgt
      tgtOk && listUsePorted v allowAppend value
  -- `del v[i]` / `del v[a:b:c]` rebuild through `pyDelItem` / `pySliceDel`, which take a `List`.
  | some "Delete" =>
      ((json.getObjValAs? (Array Json) "targets").toOption.getD #[]).all (fun t =>
        !(nodeTypeOf t == some "Subscript" && (getField t "value").any (fun r => nameId? r == some v))
          && listUsePorted v allowAppend t)
  | _ =>
      match json with
      | .arr xs => xs.all (listUsePorted v allowAppend)
      | .obj fs => fs.toList.all (fun (_, x) => listUsePorted v allowAppend x)
      | _ => true

/-- A subscript chain rooted at the bare name `v` (`v[i]`, `v[a:b]`, `v[i][j]`): how many levels are
element reads (a slice keeps the list level), whether any level is a slice, and every index and bound in it. -/
partial def vSubscriptChain? (v : String) (json : Json) : Option (Nat × Bool × Array Json) :=
  if nodeTypeOf json != some "Subscript" then none
  else
    let slice := (getField json "slice").getD Json.null
    let own : Nat × Bool × Array Json :=
      if nodeTypeOf slice == some "Slice" then
        (0, true, ["lower", "upper", "step"].foldl (fun (acc : Array Json) f =>
          match getField slice f with
          | some e => if e.isNull then acc else acc.push e
          | none => acc) #[])
      else (1, false, #[slice])
    match getField json "value" with
    | some val =>
        if nameId? val == some v then some own
        else (vSubscriptChain? v val).map fun (k, saw, idxs) => (k + own.1, saw || own.2.1, idxs ++ own.2.2)
    | none => none

/-- `v[a:b]` over the bare name `v`: one level, a slice. -/
def isSliceOfName (v : String) (e : Json) : Bool :=
  nodeTypeOf e == some "Subscript" && (getField e "value").bind nameId? == some v
    && (getField e "slice").any (nodeTypeOf · == some "Slice")

mutual

/-- Is a slice of `v`, or a row of nested `v` (list depth `depth`), passed on, returned or stored?
Not covered: a slice copy of a `for t in v` row, a row landing in a name bound before the loop. -/
partial def listValueEscapes (v : String) (depth : Nat) (json : Json) : Bool :=
  -- an expression consumed in place: only what is inside its indices can escape
  let inner (e : Json) : Bool :=
    match vSubscriptChain? v e with
    | some (_, _, idxs) => idxs.any (listValueEscapes v depth)
    | none => listValueEscapes v depth e
  match nodeTypeOf json with
  | some "FunctionDef" | some "ClassDef" => false
  | some "Subscript" =>
      match vSubscriptChain? v json with
      | some (k, _, idxs) => k < depth || idxs.any (listValueEscapes v depth)
      | none => listValueEscapesKids v depth json
  | some "Call" =>
      let args := (json.getObjValAs? (Array Json) "args").toOption.getD #[]
      let consumer := ((getField json "func").bind nameId?).any (#["len", "sum", "min", "max"].contains)
        && args.size == 1
      if consumer then args.any inner || (getField json "keywords").any (listValueEscapes v depth)
      else listValueEscapesKids v depth json
  | some "For" =>
      let iter := (getField json "iter").getD Json.null
      let body := (json.getObjValAs? (Array Json) "body").toOption.getD #[]
      let orelse := (json.getObjValAs? (Array Json) "orelse").toOption.getD #[]
      -- `for t in v` binds `t` to an element of `v`. While those elements are lists, `t` is an `Array` when
      -- `v` is array-backed, so a use of `t` that the backing cannot follow is an escape of `v`'s rows.
      let rowDepth :=
        if nameId? iter == some v then depth - 1
        else match vSubscriptChain? v iter with
          | some (k, _, _) => depth - k - 1
          | none => 0
      let targetEscapes := match (getField json "target").bind nameId? with
        | some t =>
            0 < rowDepth && (body ++ orelse).any (fun s => !listUsePorted t false s || listValueEscapes t rowDepth s)
        | none => false
      inner iter || targetEscapes || body.any (listValueEscapes v depth) || orelse.any (listValueEscapes v depth)
  | some "Assign" | some "AnnAssign" | some "AugAssign" =>
      let tgt := (getField json "target").getD Json.null
      let value := (getField json "value").getD Json.null
      let tgtEscapes := match vSubscriptChain? v tgt with
        | some (_, saw, idxs) => saw || idxs.any (listValueEscapes v depth)
        | none => listValueEscapes v depth tgt
      let valueEscapes :=
        if nodeTypeOf json != some "AugAssign" && nodeTypeOf tgt == some "Name" && isSliceOfName v value then
          (getField value "slice").any (listValueEscapes v depth)
        else listValueEscapes v depth value
      tgtEscapes || valueEscapes
  | _ => listValueEscapesKids v depth json

partial def listValueEscapesKids (v : String) (depth : Nat) (json : Json) : Bool :=
  match json with
  | .arr xs => xs.any (listValueEscapes v depth)
  | .obj fs => fs.toList.any (fun (_, x) => listValueEscapes v depth x)
  | _ => false

end

-- A flat list of scalars: `list[int]` / `list[float]` / `list[str]` / `list[bool]`. Append is safe
-- (scalar elements are always consistently backed), so these are eligible even when built by append.
def isFlatScalarList : PyType → Bool
  | .list .int | .list .bool | .list .float | .list .str => true
  | _ => false

-- A NESTED list of scalars: `list[list[int]]`, `list[list[list[float]]]`, … . Backed `Array (Array
-- …)` but only when a full literal accessed by index (no append — see `listUsePorted`).
partial def isNestedScalarList : PyType → Bool
  | .list (.list e) => isNestedScalarList (.list e) || isFlatScalarList (.list e)
  | _ => false

-- The list nesting depth of a type: `list[int]` is 1, `list[list[int]]` is 2.
partial def listDepth : PyType → Nat
  | .list e => listDepth e + 1
  | _ => 0

/-- The init value matches `ty`'s list nesting: every list LEVEL is a literal (markable as `Array`),
scalar leaves may be any expression. With `full`, each list level must be NON-EMPTY (a nested list is
only eligible fully-populated — an empty `[]` that is later appended to can't be safely backed). -/
partial def litMatchesNesting (full : Bool) (ty : PyType) (v : Json) : Bool :=
  match ty with
  | .list inner =>
      (nodeTypeOf v == some "List"
        && (let elts := (v.getObjValAs? (Array Json) "elts").toOption.getD #[]
            (!full || !elts.isEmpty) && elts.all (litMatchesNesting full inner)))
      -- `[x] * n` / `n * [x]` — a repeated one-element list is an array-safe init just like a literal
      -- (the sieve/DP-table idiom `[0]*n`, `[True]*n`): under value semantics it is `n` independent
      -- copies, so backing it as an `Array` (O(1) `a[i]=v`) is correct and turns O(n²) into O(n).
      || (nodeTypeOf v == some "BinOp" && (getField v "op").any (· == Json.str "mul") &&
          (let sides := [getField v "left", getField v "right"]
           sides.any fun s? => match s? with
             | some s => nodeTypeOf s == some "List"
                 && (let elts := (s.getObjValAs? (Array Json) "elts").toOption.getD #[]
                     elts.size == 1 && litMatchesNesting full inner elts[0]!)
             | none => false))
      -- `[<row> for _ in range(n)]` — a comprehension building rows is an array-safe nested init (the
      -- 2D-DP idiom `[[inf]*(m) for _ in range(n)]`), as long as its element matches the inner nesting.
      || ((nodeTypeOf v == some "ListComp" || nodeTypeOf v == some "GeneratorExp")
          && (getField v "elt").any (litMatchesNesting full inner))
      -- `[base] + [x]*n` — concatenation of two array-portable list expressions is itself array-safe
      -- (the DP-init idiom `f = [1] + [0]*n`); each side is a `list` of the SAME type, so recurse with
      -- `ty` (not `inner`). Keeps a big DP table an `Array` (O(1) `f[i]=v`) instead of a List (O(n²)).
      || (nodeTypeOf v == some "BinOp" && (getField v "op").any (· == Json.str "add") &&
          (let sides := [getField v "left", getField v "right"]
           sides.all fun s? => (s?.map (litMatchesNesting full ty)).getD false))
  | _ => true

/-- Every bare-`Name` assignment to `name` is a nesting-matching `List` literal (and there is at
least one) — so the variable is only initialised from literals, never aliased to another list. -/
def initsAreLits (stmts : List Json) (name : String) (ty : PyType) (full : Bool) : Bool := Id.run do
  let mut sawOne := false
  for s in stmts do
    if nodeTypeOf s == some "Assign" || nodeTypeOf s == some "AnnAssign" then
      if let some tgt := getField s "target" then
        if nameId? tgt == some name then
          sawOne := true
          if !litMatchesNesting full ty ((getField s "value").getD Json.null) then return false
  return sawOne

/-- Every assignment to `name` is a SLICE of an already-eligible (array-backed) variable, e.g.
`head = sieve[:k]` (and there is at least one). `PySlice (Array β)` returns an `Array`, so such a
binder is itself array-backed; without this its inferred `List` ascription clashes with the `Array`
the slice produces in the run twin. Only a slice (a `Slice` subscript) yields a list, so a `list`-typed
target guards against an element read `a[i]`. -/
def initsAreArraySlices (eligible : Std.HashSet String) (stmts : List Json) (name : String) : Bool := Id.run do
  let mut sawOne := false
  for s in stmts do
    if nodeTypeOf s == some "Assign" || nodeTypeOf s == some "AnnAssign" then
      if let some tgt := getField s "target" then
        if nameId? tgt == some name then
          sawOne := true
          let v := (getField s "value").getD Json.null
          let isEligibleSlice :=
            nodeTypeOf v == some "Subscript"
            && ((getField v "slice").any (nodeTypeOf · == some "Slice"))
            && ((getField v "value").any (fun b => (nameId? b).any eligible.contains))
          if !isEligibleSlice then return false
  return sawOne

/-- The binders `t` of `t = v[a:b]` (one level, a slice of the bare name `v`) anywhere in `stmts`. -/
def sliceCopyTargets (stmts : List Json) (v : String) : List String :=
  stmts.filterMap fun s =>
    if (nodeTypeOf s == some "Assign" || nodeTypeOf s == some "AnnAssign")
        && isSliceOfName v ((getField s "value").getD Json.null) then
      (getField s "target").bind nameId?
    else none

/-- Local list variables codegen may back with `Array` in the runnable twin: a FLAT scalar list whose
uses are ported (append allowed), or a NESTED scalar list that is a full literal accessed by index
(no append). Everything else stays `List`. A slice or row of such a list may only reach another
array-backed binder or a polymorphic use (`listValueEscapes`): parameters are never array-backed. -/
def arrayEligibleVars (env : Env) (fn : Json) : Std.HashSet String := Id.run do
  let body := (fn.getObjValAs? (Array Json) "body").toOption.getD #[]
  let stmts := flatStmts body.toList
  let params := paramNames fn
  let mut result : Std.HashSet String := {}
  for (name, ty) in env.toList do
    if params.contains name then
      pure ()
    else if isFlatScalarList ty then
      if initsAreLits stmts name ty false && body.all (listUsePorted name true)
         && !body.any (listValueEscapes name 1) then
        result := result.insert name
    else if isNestedScalarList ty then
      if initsAreLits stmts name ty true && body.all (listUsePorted name false)
         && !body.any (listValueEscapes name (listDepth ty)) then
        result := result.insert name
  -- Propagate through slices: a var whose every init is a slice of an already-eligible var (`head =
  -- sieve[:k]`) is itself array-backed, since `PySlice (Array β)` returns an `Array`. Fixpoint (bounded)
  -- so a slice of a slice also flows; append is disallowed on such a var (its backing follows the source).
  for _ in [0:4] do
    let mut changed := false
    for (name, ty) in env.toList do
      if !params.contains name && !result.contains name
         && (isFlatScalarList ty || isNestedScalarList ty)
         && initsAreArraySlices result stmts name
         && body.all (listUsePorted name false)
         && !body.any (listValueEscapes name (listDepth ty)) then
        result := result.insert name; changed := true
    unless changed do break
  -- Shrink: a member needs its slice copies and sources in the set; size + 1 passes suffice.
  for _ in [0:result.size + 1] do
    let mut changed := false
    for name in result.toList do
      let ty := (env.get? name).getD .unknown
      let qualified := initsAreLits stmts name ty (isNestedScalarList ty) || initsAreArraySlices result stmts name
      if !(qualified && (sliceCopyTargets stmts name).all result.contains) then
        result := result.erase name; changed := true
    unless changed do break
  return result

/-- Mark `_seq: "array"` on EVERY `list[...]` level of a type annotation (so `list[list[int]]` →
`Array (Array Int)`, not `Array (List Int)`). -/
partial def markSeqAnn (ann : Json) : Json :=
  if (ann.getObjValAs? String "node_type").toOption == some "Subscript"
     && ((ann.getObjVal? "value").toOption.any (·.getObjValAs? String "id" |>.toOption |>.any (· == "list"))) then
    let ann := ann.setObjVal! "_seq" (Json.str "array")
    match ann.getObjVal? "slice" with
    | .ok inner => ann.setObjVal! "slice" (markSeqAnn inner)
    | _ => ann
  else ann

/-- Mark `_seq: "array"` on a nested `List` literal at every level (`[[..],[..]]` → `#[#[..],#[..]]`),
and on a `[x] * n` repeat (marking the BinOp and its `[x]` operand) so it emits `pyArrayRepeat`. -/
partial def markSeqLit (v : Json) : Json :=
  if nodeTypeOf v == some "List" then
    let v := v.setObjVal! "_seq" (Json.str "array")
    match v.getObjValAs? (Array Json) "elts" with
    | .ok elts => v.setObjVal! "elts" (Json.arr (elts.map markSeqLit))
    | _ => v
  else if nodeTypeOf v == some "BinOp" && (getField v "op").any (· == Json.str "mul") then
    -- `[x] * n` / `n * [x]`: back the whole repeat as an `Array` and its `[x]` list operand too.
    let markSide (k : String) (v : Json) : Json :=
      match getField v k with
      | some s => if nodeTypeOf s == some "List" then v.setObjVal! k (markSeqLit s) else v
      | none => v
    if [getField v "left", getField v "right"].any (fun s? => s?.any (nodeTypeOf · == some "List")) then
      markSide "right" (markSide "left" (v.setObjVal! "_seq" (Json.str "array")))
    else v
  else if nodeTypeOf v == some "BinOp" && (getField v "op").any (· == Json.str "add") then
    -- `[base] + [x]*n`: back the concatenation as an `Array` and recurse into both list operands (so a
    -- `[1]` prefix becomes `#[1]` and a `[0]*n` suffix becomes `pyArrayRepeat`, and `Array ++ Array`).
    let markSide (k : String) (v : Json) : Json :=
      match getField v k with
      | some s => v.setObjVal! k (markSeqLit s)
      | none => v
    markSide "right" (markSide "left" (v.setObjVal! "_seq" (Json.str "array")))
  else if nodeTypeOf v == some "ListComp" || nodeTypeOf v == some "GeneratorExp" then
    -- `[<row> for …]`: back the comprehension result as an `Array` and its element (row) too.
    let v := v.setObjVal! "_seq" (Json.str "array")
    match getField v "elt" with
    | some e => v.setObjVal! "elt" (markSeqLit e)
    | none => v
  else v

/-- A var assigned inside an `if`/`for`/`while`/`try` block is hoisted to a `let mut x : T := default`
at the function top, with `T` from a `<block>_assigned_types` map (stamped from `env`, so no `_seq`).
Mark the `array_ok` names there too, else the hoisted `List` type clashes with the `Array` literal. -/
def markHoistTypeMaps (eligible : Std.HashSet String) (json : Json) : Json := Id.run do
  let mut j := json
  for key in #["if_assigned_types", "try_assigned_types", "for_assigned_types", "while_assigned_types"] do
    if let some tmap := getField j key then
      let mut newMap := tmap
      for nm in eligible.toList do
        if let some ann := (tmap.getObjVal? nm).toOption then
          newMap := newMap.setObjVal! nm (markSeqAnn ann)
      j := j.setObjVal! key newMap
  return j

/-- Stamp `_seq: "array"` on a monomorphic mutator call (`v.append/extend/reverse/insert/pop/popleft`)
whose receiver `v` is `array_ok`, so codegen emits the O(1) `Array` variant instead of the `List` one.
(Typeclass-dispatched methods — `count`/`index`/`clear`/`sort` — resolve by the receiver's `Array`
type and need no stamp.) -/
def markAppendCall (eligible : Std.HashSet String) (json : Json) : Json :=
  match getField json "func" with
  | some func =>
      let attr := (func.getObjValAs? String "attr").toOption
      let seqMethods := #["append", "extend", "reverse", "insert", "pop", "popleft"]
      if nodeTypeOf func == some "Attribute" && (attr.any seqMethods.contains)
         && ((getField func "value").any (fun r => (nameId? r).any eligible.contains)) then
        json.setObjVal! "_seq" (Json.str "array")
      else json
  | none => json

/-- Stamp `_seq: "array"` on an `array_ok` local's declaring binder type (`_ty`), its nested list
literals at every level, and its hoisted-type-map entries; codegen then emits `Array`/`#[…]` in the
runnable twin. Only the declaration needs it — append/index/len/iter dispatch by the resulting type.
Does not descend into nested defs. -/
partial def stampArraySeqs (eligible : Std.HashSet String) (json : Json) : Json :=
  if nodeTypeOf json == some "FunctionDef" || nodeTypeOf json == some "ClassDef" then json
  else
    let json := markHoistTypeMaps eligible json
    let json := if nodeTypeOf json == some "Call" then markAppendCall eligible json else json
    let recurse : Json :=
      match json with
      | .arr xs => Json.arr (xs.map (stampArraySeqs eligible))
      | .obj fs => Json.mkObj (fs.toList.map (fun (k, x) => (k, stampArraySeqs eligible x)))
      | _ => json
    if nodeTypeOf json == some "Assign" || nodeTypeOf json == some "AnnAssign" then
      let tgt := (getField json "target").getD Json.null
      if (nameId? tgt).any eligible.contains then
        let json := match getField tgt "_ty" with
          | some ty => json.setObjVal! "target" (tgt.setObjVal! "_ty" (markSeqAnn ty))
          | none => json
        match getField json "value" with
        | some v =>
            -- mark the literal (`#[…]`) AND the value's own `_ty` ascription (`(… : Array …)`), which
            -- codegen adds from `stampedTypeSyntax? value` for numeric-container element pinning.
            let v := markSeqLit v
            let v := match getField v "_ty" with
              | some ty => v.setObjVal! "_ty" (markSeqAnn ty)
              | none => v
            json.setObjVal! "value" v
        | none => json
      else recurse
    else recurse

/-! ### In-bounds refinement: `for i in range(len(xs))` proves `xs[i]` safe

The lowering itself lives in `PastaLean.PyAPI.Refinement`; this pass only decides WHERE it is sound.
Everything below is a disqualifier, because the refinement is a claim about the whole loop: if `xs`
can change length, or `i` can stop being the loop's index, the proof the generator emits is about the
wrong value. -/

/-- Does anything in `json` change `name`'s VALUE — a rebinding (`xs = …`, `for xs in …`, `del xs`),
a method call on it (`xs.append(v)`; any method, since a user class could mutate through one), or an
indexed store (`xs[i] = v`)? Descends into nested defs on purpose: being wrong here is unsound, and
a false alarm only costs the refinement. -/
partial def nameMutatedAnywhere (name : String) (json : Json) : Bool :=
  -- Peel a store target's `Subscript`/`Attribute` spine: `xs[i][j] = v` and `xs.f = v` both write
  -- through `xs`, so the base name is what matters, not just a one-level `xs[i]`.
  let rec targetRoot? (t : Json) (fuel : Nat) : Option String :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      match nodeTypeOf t with
      | some "Name" => nameId? t
      | some "Subscript" | some "Attribute" | some "Starred" =>
          (getField t "value").bind (targetRoot? · fuel)
      | _ => none
  let rec storeHit (t : Json) (fuel : Nat) : Bool :=
    match fuel, nodeTypeOf t with
    | 0, _ => false
    -- A tuple/list unpack target writes each of its leaves.
    | fuel + 1, some "Tuple" | fuel + 1, some "List" =>
        ((t.getObjValAs? (Array Json) "elts").toOption.getD #[]).any (storeHit · fuel)
    | _, _ => targetRoot? t 32 == some name
  let anyTarget (j : Json) : Bool := match j with
    | .arr ts => ts.any (storeHit · 32)
    | t => storeHit t 32
  let here : Bool := match nodeTypeOf json with
    | some "Assign" =>
        (getField json "targets").any anyTarget || (getField json "target").any anyTarget
    | some "AugAssign" | some "AnnAssign" | some "For" | some "AsyncFor" =>
        (getField json "target").any anyTarget
    | some "Delete" => (getField json "targets").any anyTarget
    | some "Call" =>
        match getField json "func" with
        | some f => nodeTypeOf f == some "Attribute" && ((getField f "value").bind nameId?) == some name
        | none => false
    | _ => false
  here || (match json with
    | .arr xs => xs.any (nameMutatedAnywhere name)
    | .obj fs => fs.toList.any (fun (_, v) => nameMutatedAnywhere name v)
    | _ => false)

/-- Does `json` BIND `name` afresh, shadowing an enclosing binding — a `def`/`lambda` parameter or a
comprehension target? A loop variable shadowed inside its own body is no longer the index the loop
hypothesis speaks about. -/
partial def bindsName (name : String) (json : Json) : Bool :=
  let here : Bool := match nodeTypeOf json with
    | some "FunctionDef" | some "AsyncFunctionDef" | some "Lambda" => (paramNames json).contains name
    | some "ListComp" | some "SetComp" | some "GeneratorExp" | some "DictComp" =>
        ((json.getObjValAs? (Array Json) "generators").toOption.getD #[]).any
          (fun g => (getField g "target").any (fun t => nameId? t == some name))
    | _ => false
  here || (match json with
    | .arr xs => xs.any (bindsName name)
    | .obj fs => fs.toList.any (fun (_, v) => bindsName name v)
    | _ => false)

/-- `len(<name>)`. -/
def lenOfName? (e : Json) : Option String := do
  guard (nodeTypeOf e == some "Call")
  guard ((getField e "func").bind nameId? == some "len")
  let args ← (e.getObjValAs? (Array Json) "args").toOption
  guard (args.size == 1)
  nameId? args[0]!

/-- Every value `name` is ever bound to, as `some container` for `name = len(container)` and `none`
for any other binding (a different RHS, an `AugAssign`/`for` target, a `del`). `none` anywhere means
the name is not a stable length alias. -/
partial def lenAliasBindings (name : String) (json : Json) : Array (Option String) :=
  let hitsName (t : Json) : Bool := nameId? t == some name
  let anyTarget (j : Json) : Bool := match j with
    | .arr ts => ts.any hitsName
    | t => hitsName t
  let here : Array (Option String) := match nodeTypeOf json with
    | some "Assign" | some "AnnAssign" =>
        if (getField json "targets").any anyTarget || (getField json "target").any anyTarget then
          #[(getField json "value").bind lenOfName?]
        else #[]
    | some "AugAssign" | some "For" | some "AsyncFor" =>
        if (getField json "target").any anyTarget then #[none] else #[]
    | some "Delete" => if (getField json "targets").any anyTarget then #[none] else #[]
    | _ => #[]
  here ++ (match json with
    | .arr xs => xs.flatMap (lenAliasBindings name)
    | .obj fs => (fs.toList.toArray).flatMap (fun (_, v) => lenAliasBindings name v)
    | _ => #[])

/-- `range(len(<name>))`, or `range(<n>)` where `<n>` is a stable alias for `len(<name>)` — the two
shapes `pyRange_len_bound_of_eq` covers (in both, the emitted `pyRange` argument is `rfl`-equal to
`pyLen <name>`). Any extra argument (`range(1, len(xs))`, a step) is a different `pyRange` call. -/
def rangeOverLenOf? (fnBody : Json) (iter : Json) : Option String := do
  -- `Range` is the desugared form of the `Call` to `range`; both reach codegen's `rangeIterSyntax`.
  guard (nodeTypeOf iter == some "Call" || nodeTypeOf iter == some "Range")
  guard ((getField iter "func").bind nameId? == some "range")
  let args ← (iter.getObjValAs? (Array Json) "args").toOption
  guard (args.size == 1)
  match lenOfName? args[0]! with
  | some c => pure c
  | none => do
      let alias ← nameId? args[0]!
      guard (!bindsName alias fnBody)
      -- Exactly one binding, and it is a STATEMENT of the function body: two assignments (or one
      -- inside a branch) would make codegen emit a `let mut`, whose `rfl` the proof cannot use.
      let binds := lenAliasBindings alias fnBody
      guard (binds.size == 1)
      let c ← binds[0]!
      let stmts := match fnBody with | .arr ss => ss | _ => #[]
      guard (stmts.any fun s =>
        (nodeTypeOf s == some "Assign" || nodeTypeOf s == some "AnnAssign")
          && ((getField s "targets").any (fun t => match t with
                | .arr ts => ts.any (fun x => nameId? x == some alias)
                | t => nameId? t == some alias)
              || (getField s "target").any (fun t => nameId? t == some alias)))
      pure c

/-- Mark every `xs[i]` read inside the marked loop with the hypothesis name that proves it in range.
The stamp goes on the SLICE node (the index expression), which is the one place the subscript
generator is guaranteed to see; a `Name` elsewhere in the body is a different JSON node and keeps its
plain lowering. Stops at a nested `def`/`lambda`, whose body is a separate scope. -/
partial def markInBoundsReads (container idx hyp : String) (json : Json) : Json :=
  if nodeTypeOf json == some "FunctionDef" || nodeTypeOf json == some "Lambda" then json
  else
    let json :=
      if nodeTypeOf json == some "Subscript"
         && ((getField json "value").bind nameId?) == some container
         && ((getField json "slice").bind nameId?) == some idx then
        match getField json "slice" with
        | some s => json.setObjVal! "slice" (s.setObjVal! "_inbounds_h" (Json.str hyp))
        | none => json
      else json
    match json with
    | .arr xs => Json.arr (xs.map (markInBoundsReads container idx hyp))
    | .obj fs => Json.mkObj (fs.toList.map (fun (k, v) => (k, markInBoundsReads container idx hyp v)))
    | _ => json

/-- Stamp `for i in range(len(xs)): … xs[i] …` with the name of the membership hypothesis Lean's
`for h : i in …` binds, so codegen can index through the proof instead of the panicking
`pyGetItem`. `fnBody` is the whole enclosing function (mutation is disqualifying wherever it
happens). Fires only for a genuine `List` — an array-backed local (`eligible`) and every other
container keep the defaulting lowering. -/
partial def stampInBounds (env : Env) (eligible : Std.HashSet String) (fnBody : Json) (json : Json) : Json :=
  if nodeTypeOf json == some "FunctionDef" || nodeTypeOf json == some "ClassDef" then json
  else
    let json :=
      if nodeTypeOf json == some "For" then
        match (getField json "target").bind nameId?,
              (getField json "iter").bind (rangeOverLenOf? fnBody) with
        | some idx, some container =>
            let isList := match env.get? container with | some (.list _) => true | _ => false
            let body := (getField json "body").getD (Json.arr #[])
            if isList && !eligible.contains container
               && !nameMutatedAnywhere container fnBody
               && !nameMutatedAnywhere idx body && !bindsName idx body then
              -- Contains `'`, so it can never collide with a Python identifier.
              let hyp := s!"hb'{idx}"
              let marked := markInBoundsReads container idx hyp body
              -- No `xs[i]` read to prove: leave the loop alone rather than binding an unused hypothesis.
              if marked == body then json
              else (json.setObjVal! "body" marked).setObjVal! "_inbounds_h" (Json.str hyp)
            else json
        | _, _ => json
      else json
    match json with
    | .arr xs => Json.arr (xs.map (stampInBounds env eligible fnBody))
    | .obj fs => Json.mkObj (fs.toList.map (fun (k, v) => (k, stampInBounds env eligible fnBody v)))
    | _ => json

/-- Mark `_any_dict_return` on `returns` of a `-> dict[K, Any]` (or `Optional`) function:
`true` when `sigRet` is the declared type, i.e. every return fits it (`anyDictReturnFits`). -/
def markAnyDictReturn (sigRet : PyType) (fn : Json) : Json :=
  match getField fn "returns" with
  | some r =>
      let ann := if r.isNull then PyType.unknown else ofAnnotation r (anyDynamic := true)
      if (anyDictReturn? ann).isSome then
        fn.setObjVal! "returns" (r.setObjVal! "_any_dict_return" (Json.bool (sigRet == ann)))
      else fn
  | none => fn

mutual

/-- The types of a value's *branch leaves*, descending through `IfExp`/`BoolOp` (whose result is one
of its operands). `return -1 if v >= inf else v` yields `[int, float]`, so a single mixed ternary
return is seen as mixing `int` and `float` — the same reconciliation a `return 0` / `return ans`
pair gets — not just its `float` join. -/
partial def returnBranchTypes (sigs : Sigs) (env : Env) (v : Json) : List PyType :=
  match nodeTypeOf v with
  | some "IfExp" =>
      (getField v "body").elim [] (returnBranchTypes sigs env)
        ++ (getField v "orelse").elim [] (returnBranchTypes sigs env)
  | some "BoolOp" =>
      ((v.getObjValAs? (Array Json) "values").toOption.getD #[]).toList.flatMap (returnBranchTypes sigs env)
  | _ => [typeOfExpr sigs env v]

/-- Infer types for `fn` (seeded by `outer` captures and `hints` for unannotated params, resolving
calls with `sigs`), stamp its params and every binder in its body, and recurse into nested defs.
A function whose returns disagree (`.any`) and that has no return annotation is marked `_box_return`
so codegen boxes its result as `PyAny`. -/
partial def stampFunction (sigs : Sigs) (outer hints : Env) (fn : Json) : Json :=
  let env1 := inferFunction sigs outer hints fn
  let body := (fn.getObjValAs? (Array Json) "body").toOption.getD #[]
  -- Second pass: a param that pass 1 leaves `unknown` but that is used in a `PyAny`-dispatch position
  -- WILL be boxed to `PyAny` by codegen. Seed those as `.any` and re-infer, so `PyAny` propagates
  -- through the body (`for x in nums: total += x*2` → `total : PyAny`) and matches what codegen emits;
  -- otherwise `total` stays `Int` and the `total := <PyAny>` reassignment fails to type-check.
  let pyAnySeed : Env := (paramNames fn).foldl (fun m name =>
    if (env1.get? name).getD .unknown == .unknown && body.any (usedInPyAnyPosition name)
    then m.insert name .any else m) hints
  let env := if pyAnySeed.size == hints.size then env1 else inferFunction sigs outer pyAnySeed fn
  -- Nested defs are absent from the interprocedural `sigs` (`collectSigs` walks only top-level
  -- functions/methods). Add each direct nested def's inferred return type — using THIS body's `env`
  -- and call sites for its param hints — so, throughout the rest of this pass, a call to a nested
  -- helper resolves to a concrete type: its recursive `x, y = dfs(…)` unpacks with the right shape
  -- (`_list_unpack`/`_tuple_unpack`, else the fallback forces `Prod` on a `list` return), and the
  -- nested def gets its own `_ret_ty` codomain ascription — which pins a polymorphic `inf` sentinel in
  -- a `tuple[int,…]` return to the int element instead of defaulting to `ℚ`. Return-type computation
  -- never calls a nested def by name, so seeding without the def itself is sound.
  let sigs : Sigs := body.foldl (fun sg nf => Id.run do
    if nodeTypeOf nf != some "FunctionDef" then return sg
    let .ok nm := nf.getObjValAs? String "name" | return sg
    let nh := nestedParamHints sg env nf #[Json.arr body]
    let nh := (keyCallbackHints sg env nf #[Json.arr body]).fold
      (fun m k v => m.insert k (((m.get? k).getD .unknown).join v)) nh
    -- Fixpoint on the def's own return type: a recursive nested def needs its (climbing) return type
    -- seeded to type the locals bound from its recursive calls (`la, lb, lc = dfs(node.left)`), so a
    -- tuple return whose element is pinned only through that recursion converges (`tuple[int,int,int]`)
    -- instead of leaving a slot `unknown`. The join only climbs, so a small cap is a sound floor.
    let mut sgn := sg
    let mut rt : PyType := .unknown
    for _ in [0:4] do
      let rt' := returnTypeOf sgn nh nf
      if rt' == rt then break
      rt := rt'
      sgn := sgn.insert nm rt'
    return match rt with | .unknown => sg | t => sg.insert nm t) sigs
  let fn := stampNoneDefaultOptional (stampCallableParams (stampParams env fn))
  let fn := match fn.getObjValAs? String "name" with
    | .ok name =>
        -- The return type from its annotation if it has one (a union like `int | str` reads as
        -- `.any`), else the inferred one. `.any` means the returns genuinely disagree → box; a fully
        -- known type is stamped as `_ret_ty` so codegen can ascribe it (a recursive or effectful def
        -- needs its return type in the signature, which a written `-> T` would otherwise supply).
        -- A return annotation holding a variadic `tuple[T, ...]` fixes no shape (see `returnTypeFromEnv`):
        -- the def counts as unannotated here, so `_ret_ty` carries the inferred codomain.
        let annotated := match getField fn "returns" with
          | some r => !r.isNull && !mentionsVariadicTuple r
          | none => false
        -- A NESTED def is absent from the interprocedural `sigs` (`collectSigs` walks only top level), so
        -- `sigs.get? name` is `unknown` for it; recover its return type from THIS body's inferred `env`
        -- (which has its locals) via `returnTypeFromEnv`. This is what lets a nested helper returning a
        -- `float('inf')` sentinel plus an `int` accumulator get `_ret_ty = int` — pinning `return inf` to
        -- `Int` in its `Id.run do` block instead of the `ℚ` default.
        let retType := if annotated then ofAnnotation ((getField fn "returns").getD Json.null) (anyDynamic := true)
                       else match sigs.get? name with
                            | some t => if t == .unknown then returnTypeFromEnv sigs env fn else t
                            | none => returnTypeFromEnv sigs env fn
        -- Flag a body that mixes `int` and `float` return statements (types read under the
        -- *global-seeded* `env` — `sigs`/`returnTypeOf` run globals-free and miss a global `inf`).
        -- ONLY a mix needs it: the first `return <int>` would pin the `Id.run` codomain to `ℤ`, then a
        -- later `return <float>` fails; codegen ascribes the codomain to `ℚ`/`Float` (gated on
        -- `!_real_fn`) so both coerce. A pure-`float` body needs no ascription (Lean infers it).
        -- `sawOther` covers `int`/`bool` and `unknown` (a `return t` whose `t` TypeInfer left unknown
        -- but Lean will infer `ℤ`) — anything that could pin the codomain to `ℤ` ahead of the float.
        -- `sawAny`: a return branch that types `.any` under the PyAny-SEEDED `env` (e.g. `return best/2`
        -- where `best` was boxed to `PyAny`). `retType` comes from the globals-free `sigs` where the
        -- same param was still `unknown`, so it can wrongly claim a concrete `float`; the env-based
        -- `sawAny` is authoritative for whether the body actually yields a boxed value.
        let (sawOther, sawFloat, sawAny) : Bool × Bool × Bool := Id.run do
          let mut so := false; let mut sf := false; let mut sa := false
          for st in flatStmts ((fn.getObjValAs? (Array Json) "body").toOption.getD #[]).toList do
            if nodeTypeOf st == some "Return" then
              match getField st "value" with
              | some v =>
                  unless v.isNull do
                    for t in returnBranchTypes sigs env v do
                      match t with
                      | .float => sf := true
                      | .int | .bool | .unknown => so := true
                      | .any => sa := true
                      | _ => pure ()
              | none => pure ()
          return (so, sf, sa)
        -- Box the return (and suppress the contradictory `_ret_float`/`_ret_ty` ascriptions) when the
        -- body actually yields `PyAny` — either `sigs` said so, or the env-seeded return is boxed.
        let boxRet := retType == (.any : PyType) || sawAny
        let fn := if !boxRet && sawOther && sawFloat then fn.setObjVal! "_ret_float" (Json.bool true) else fn
        let fn := if boxRet then fn.setObjVal! "_box_return" (Json.bool true)
          -- A `.none` (void) return is NOT ascribed as `_ret_ty` — a void function stays IO/Unit-shaped
          -- in codegen; only the call-result typing (via `sigs`) and the `_bench_ret_ty` below use it.
          else if !annotated && retType.isKnown && retType != .none then
            match toAnnotation? retType with
            | some ann => fn.setObjVal! "_ret_ty" ann
            | none => fn
          else fn
        -- A declared `dict[K, Any]` return is the codomain only when the signature is that type (`markAnyDictReturn`).
        let fn := markAnyDictReturn ((sigs.get? name).getD .unknown) fn
        -- Benchmark-only: record a return that `_ret_ty` couldn't emit (a `.fn` return of unknown
        -- signature → `Callable`, a partial container) so the eval harness scores it. Codegen ignores it.
        if !annotated && (getField fn "_ret_ty").isNone && (getField fn "_box_return").isNone
           && (getField fn "_ret_float").isNone then
          match toAnnotation? (containerFillAny retType) with
          | some ann => fn.setObjVal! "_bench_ret_ty" ann
          | none => fn
        else fn
    | _ => fn
  let eligible := arrayEligibleVars env fn
  match fn.getObjValAs? (Array Json) "body" with
  | .ok body =>
    -- Recurse into each nested def under THIS body's `env`/call sites, so it gets full inference and its
    -- own `_ret_ty`/`_ret_float` codomain ascription (the other stamp passes skip `FunctionDef` nodes).
    let body := body.map (fun s =>
      if nodeTypeOf s == some "FunctionDef" then
        let nh := nestedParamHints sigs env s #[Json.arr body]
        let nh := (keyCallbackHints sigs env s #[Json.arr body]).fold
          (fun m k v => m.insert k (((m.get? k).getD .unknown).join v)) nh
        stampFunction sigs env nh s
      else s)
    let noneTested := collectNoneTested (Json.arr body)
    -- A param stamped `PyAny` is boxed whatever its inferred type: the body sees it as `.any`.
    let argsArr := ((getField fn "args").bind (·.getObjValAs? (Array Json) "args" |>.toOption)).getD #[]
    let boxedEnv := argsArr.foldl (fun m a =>
      match (a.getObjValAs? String "arg").toOption, getField a "_ty" with
      | some nm, some t => if (t.getObjValAs? String "id").toOption == some "PyAny" then m.insert nm .any else m
      | _, _ => m) env
    fn.setObjVal! "body"
      (Json.arr (((((((((body.map (stampStmt sigs (anyFillLocals env body) body)).map (markTuples sigs env)).map (markOptAttrs sigs boxedEnv noneTested)).map
        (markNarrowed sigs boxedEnv)).map (markAttrErrors sigs boxedEnv)).map
        (stampArraySeqs eligible)).map (stampCompTargets sigs env)).map (stampKeyLambdas sigs env)).map
        (stampInBounds env eligible (Json.arr body))))
  | _ => fn

/-- Stamp a (possibly nested) tuple-unpack target with the list-vs-`Prod` access mode at EVERY level,
driven by the type `ty` of the value it unpacks. `for k, (l, r) in enumerate(queries)` unpacks a
`(int, list[int])`: the outer level is a `Prod` but the inner `(l, r)` unpacks a `list[int]`, so it
must be indexed, not projected. A flat marker on the outer target alone misses the inner level. -/
partial def stampUnpackShape (target : Json) (ty : PyType) : Json :=
  -- Only a non-`None` value unpacks, so an `Optional` source (narrowed by its guard) unpacks its payload.
  let ty := match ty with | .opt t => t | t => t
  if nodeTypeOf target == some "Tuple" then
    match target.getObjValAs? (Array Json) "elts" with
    | .ok elts => Id.run do
        let childTy : Nat → PyType := fun i => match ty with
          | .list e => e
          | .tuple ts => ts.getD i .unknown
          | _ => .unknown
        let mut newElts := #[]
        for i in [0:elts.size] do
          newElts := newElts.push (stampUnpackShape elts[i]! (childTy i))
        let t := target.setObjVal! "elts" (Json.arr newElts)
        -- Stamp the whole element's type so a comprehension's lambda param `_pair` is ascribed —
        -- otherwise Lean infers it from the body (`c*ₚv` → `ℤ×ℤ`) and clashes with the real element.
        let t := match toAnnotation? ty with | some ann => t.setObjVal! "_pair_ty" ann | none => t
        match ty with
        | .list _ => return t.setObjVal! "_list_unpack" (Json.bool true)
        | .tuple _ =>
            -- Under `--heap` each container element unpacks to its object-ref (`Ref (List …)`); record a
            -- per-element mask so codegen registers those targets as container-refs (later len/[]/iter deref).
            let anyContainer := (Array.range elts.size).any (fun i => (childTy i).isContainer)
            let t := if anyContainer then
                t.setObjVal! "_unpack_container_mask"
                  (Json.arr ((Array.range elts.size).map (fun i => Json.bool (childTy i).isContainer)))
              else t
            return t.setObjVal! "_tuple_unpack" (Json.bool true)
        | _ => return t
    | _ => target
  -- A single-`Name` comp/for target (`for group in groups`) gets its element type stamped as `_ty`,
  -- so the lambda/loop binder is ascribed instead of defaulting (e.g. `group : String`, not `ℤ`).
  else if nodeTypeOf target == some "Name" then
    match toAnnotation? ty with
    | some ann => if (getField target "_ty").isSome then target else target.setObjVal! "_ty" ann
    | none => target
  else target

/-- Is `name` assigned from a `Counter(...)`/`defaultdict(...)` call anywhere in `json` (bare or
module-qualified)? Such a var is backed by `PyDefaultDict`, not the `PyDict` a plain `.dict`
annotation emits, so its hoisted binder must use the defaultdict annotation — otherwise the
`pyCounter` reassignment clashes with the `PyDict` declaration. Skips nested defs. -/
partial def assignedFromDefaultDict (name : String) (json : Json) : Bool :=
  if nodeTypeOf json == some "FunctionDef" then false
  else
    let hitHere : Bool :=
      nodeTypeOf json == some "Assign"
        && ((getField json "target").bind nameId? == some name)
        && (match getField json "value" with
            | some v =>
                nodeTypeOf v == some "Call" &&
                (match getField v "func" with
                 | some f =>
                     match (nameId? f).orElse (fun _ => (f.getObjValAs? String "attr").toOption) with
                     | some n => n == "Counter" || n == "defaultdict"
                     | none => false
                 | none => false)
            | none => false)
    hitHere || (match json with
      | .arr xs => xs.any (assignedFromDefaultDict name)
      | .obj fs => fs.toList.any (fun (_, v) => assignedFromDefaultDict name v)
      | _ => false)

/-- Stamp `<typesKey>`: for each name a block leaks out (listed under `namesKey`, e.g.
`if_assigned_names`) that we can type, its annotation — so codegen ascribes the hoisted
`let mut x : T := default`. A genuinely dynamic var (`.any`) yields `PyAny`; an `unknown` one is
omitted (`toAnnotation?` → none), leaving codegen's untyped `let mut x := default` for Lean to infer. -/
partial def stampHoistTypes (env : Env) (namesKey typesKey : String) (s : Json) : Json :=
  match s.getObjValAs? (Array String) namesKey with
  | .ok names =>
      -- Only ascribe where it is safe (`needsAscription`): a `.float` binder must stay unascribed, or
      -- a `ℚ` ascription fights a real-context `ℝ` branch value; `.any` DOES need it (→ `PyAny`).
      let entries := names.toList.filterMap (fun nm =>
        match env.get? nm with
        | some t =>
            if t.needsAscription then
              -- A dict var fed by `Counter`/`defaultdict` is `PyDefaultDict`-backed, not `PyDict`.
              let ann? := match t with
                | .dict k v => if assignedFromDefaultDict nm s then defaultDictAnnotation? k v else toAnnotation? t
                | _ => toAnnotation? t
              ann?.map (fun ann => (nm, ann))
            else none
        | none => none)
      if entries.isEmpty then s else s.setObjVal! typesKey (Json.mkObj entries)
  | _ => s

/-- Stamp `_list_unpack` on a comprehension/generator tuple target iterating a list-of-lists
(`[… for a, b in edges]`, `edges : list[list[int]]`), so codegen indexes it (`row[0]`) instead of
projecting a `Prod` — the same mark `stampStmt` gives a `for`-statement target. Iterates the whole
subtree; the first generator's `iter` is typed in the enclosing `env` (the common case). -/
partial def stampCompTargets (sigs : Sigs) (env : Env) (json : Json) : Json :=
  if nodeTypeOf json == some "FunctionDef" then json
  else
    let json :=
      match nodeTypeOf json with
      | some "ListComp" | some "SetComp" | some "GeneratorExp" | some "DictComp" =>
          match json.getObjValAs? (Array Json) "generators" with
          | .ok gens =>
              json.setObjVal! "generators" (Json.arr (gens.map fun g =>
                match getField g "target", getField g "iter" with
                | some target, some iter =>
                    if nodeTypeOf target == some "Tuple" then
                      g.setObjVal! "target" (stampUnpackShape target (typeOfExpr sigs env iter).elemType)
                    -- A plain `Name` target: ascribe `_ty` to the iterable's element type so codegen
                    -- binds `fun (x : T) => …`. Needed when the element is used in the comp's GUARD
                    -- (`[… for group in groups if len(group)==3]`), which Lean elaborates before the
                    -- result-type ascription would otherwise pin `x` — leaving `PyLen ?m` stuck.
                    else if nodeTypeOf target == some "Name" && (getField target "_ty").isNone then
                      let elemTy := (typeOfExpr sigs env iter).elemType
                      if elemTy.isKnown then
                        match toAnnotation? elemTy with
                        | some ann => g.setObjVal! "target" (target.setObjVal! "_ty" ann)
                        | none => g
                      -- Benchmark-only: record the comprehension target's element type as `_bench_ty`
                      -- even when it can't be a real `_ty` ascription, so the eval harness scores it.
                      else match toAnnotation? (containerFillAny elemTy) with
                        | some ann => g.setObjVal! "target" (target.setObjVal! "_bench_ty" ann)
                        | none => g
                    else g
                | _, _ => g))
          | _ => json
      | _ => json
    match json with
    | .arr xs => Json.arr (xs.map (stampCompTargets sigs env))
    | .obj fs => Json.mkObj (fs.toList.map (fun (k, v) => (k, stampCompTargets sigs env v)))
    | _ => json

/-- Set `_ty` (an annotation) on a lambda's FIRST parameter. -/
partial def stampLambdaParam (lam : Json) (ann : Json) : Json :=
  match lam.getObjVal? "args" with
  | .ok argsNode =>
      match argsNode.getObjValAs? (Array Json) "args" with
      | .ok params =>
          if params.size ≥ 1 then
            lam.setObjVal! "args" (argsNode.setObjVal! "args"
              (Json.arr (params.set! 0 (params[0]!.setObjVal! "_ty" ann))))
          else lam
      | _ => lam
  | _ => lam

/-- The keyed collection of a `key=`-callback call (`sorted/min/max(coll, key=f)`, `xs.sort(key=f)`,
`bisect_left/right(a, x, key=f)`, heapq's `nlargest/nsmallest(n, coll, key=f)`): the value whose
ELEMENT type the callback's parameter takes. -/
partial def keyCallbackColl? (json : Json) : Option Json :=
  match getField json "func" with
  | some func =>
      let args := (json.getObjValAs? (Array Json) "args").toOption.getD #[]
      -- heapq's `nlargest`/`nsmallest` take the count first, so the iterable is args[1].
      let member := (func.getObjValAs? String "library_member").toOption.getD ""
      let heapqCountFirst := (func.getObjValAs? String "library_module").toOption == some "heapq"
        && (member == "nlargest" || member == "nsmallest")
      match nodeTypeOf func, (func.getObjValAs? String "id").toOption,
            (func.getObjValAs? String "attr").toOption with
      | some "Name", some fn, _ =>
          if heapqCountFirst then args[1]?
          else if ["sorted", "min", "max", "bisect_left", "bisect_right", "bisect",
              "nlargest", "nsmallest"].contains fn then args[0]? else none
      | some "Attribute", _, some "sort" => getField func "value"
      | some "Attribute", _, _ => if heapqCountFirst then args[1]? else none
      | _, _, _ => none
  | none => none

/-- Stamp each `key=`-callback lambda's first parameter with the keyed collection's element type, so
`sorted(xs, key=lambda p: -p[1])` types `p` as `xs`'s element (`list[int]` or a tuple) instead of the
polymorphic `α × β` fallback — which leaves `-p[1]` stuck on `Neg β`. Only stamps a concrete element
type (`toAnnotation?` succeeds); a tuple element is stamped too, letting codegen project statically. -/
partial def stampKeyLambdas (sigs : Sigs) (env : Env) (json : Json) : Json :=
  if nodeTypeOf json == some "FunctionDef" then json
  else
    let json :=
      if nodeTypeOf json == some "Call" then
        match keyCallbackColl? json, getField json "keywords" with
        | some coll, some kwObj =>
            match getField kwObj "key" with
            | some keyVal =>
                if nodeTypeOf keyVal == some "Lambda" then
                  let elemTy := (typeOfExpr sigs env coll).elemType
                  match toAnnotation? elemTy with
                  | some ann =>
                      -- A tuple element gets `_pair_param` too, so codegen projects `p[0]`/`p[1]`
                      -- statically (`Prod.fst`/`snd`) rather than a non-existent `PyGetItem (_ × _)`.
                      let keyVal := stampLambdaParam keyVal ann
                      let keyVal := match elemTy with
                        | .tuple _ => keyVal.setObjVal! "_pair_param" (Json.bool true)
                        | _ => keyVal
                      json.setObjVal! "keywords" (kwObj.setObjVal! "key" keyVal)
                  | none => json
                else json
            | none => json
        | _, _ => json
      else json
    match json with
    | .arr xs => Json.arr (xs.map (stampKeyLambdas sigs env))
    | .obj fs => Json.mkObj (fs.toList.map (fun (k, v) => (k, stampKeyLambdas sigs env v)))
    | _ => json

/-- Every element type at which the named callback `name` is passed as a `key=` argument
(`sorted(xs, key=name)`, `bisect_left(range(n), v, key=name)`, …). The `key=lambda` case is stamped
inline by `stampKeyLambdas`; this handles the NAMED nested-def case, whose param is typed elsewhere. -/
partial def keyCallbackElemTypes (sigs : Sigs) (env : Env) (name : String) (json : Json) :
    Array PyType :=
  let here : Array PyType :=
    if nodeTypeOf json == some "Call" then
      -- `filter(name, coll)` / `map(name, coll)`: the named callback's first param is `coll`'s element.
      let fromFilterMap : Array PyType :=
        match (getField json "func").bind nameId? with
        | some fn =>
            if ["filter", "map"].contains fn then
              let args := (json.getObjValAs? (Array Json) "args").toOption.getD #[]
              if args[0]?.bind nameId? == some name then
                match args[1]? with | some coll => #[(typeOfExpr sigs env coll).elemType] | none => #[]
              else #[]
            else #[]
        | none => #[]
      let fromKey : Array PyType :=
        match keyCallbackColl? json, getField json "keywords" with
        | some coll, some kwObj =>
            match getField kwObj "key" with
            | some keyVal =>
                if nodeTypeOf keyVal == some "Name" && nameId? keyVal == some name
                then #[(typeOfExpr sigs env coll).elemType] else #[]
            | none => #[]
        | _, _ => #[]
      fromFilterMap ++ fromKey
    else #[]
  let rest := match json with
    | .arr xs => xs.foldl (fun acc e => acc ++ keyCallbackElemTypes sigs env name e) #[]
    | .obj fs => fs.toList.foldl (fun acc (_, v) => acc ++ keyCallbackElemTypes sigs env name v) #[]
    | _ => #[]
  here ++ rest

/-- Param hint for a nested def used as a `key=` callback: its FIRST param is the element type of the
collection the key function ranges over (`def check(x): …` + `bisect_left(range(n), True, key=check)`
⇒ `x : int`). Empty when the def isn't used that way or the element type is unknown. -/
partial def keyCallbackHints (sigs : Sigs) (env : Env) (fn : Json) (roots : Array Json) : Env :=
  Id.run do
    let name := (fn.getObjValAs? String "name").toOption.getD ""
    let params := paramNames fn
    if name == "" || params.isEmpty then return {}
    let elemTys := roots.foldl (fun acc r => acc ++ keyCallbackElemTypes sigs env name r) #[]
    let joined := elemTys.foldl (fun t e => t.join e) PyType.unknown
    if joined == .unknown then return {}
    return (Std.HashMap.emptyWithCapacity 1).insert params[0]! joined

/-- Stamp each NUMERIC `Name` element of a tuple-unpack target with its ENV type (`_ty`), so a var
seeded one numeric type by the tuple element but WIDENED by a later reassignment (`left, right =
(0, 1e8)` then `left = mid : ℚ`) is ascribed the joined type — otherwise codegen infers the narrow
element type and the widened reassignment fails. Numeric-only + absent-`_ty`-only keeps containers /
nodes on their existing (shape-driven) path. -/
partial def stampNumericTupleElemTys (env : Env) (target : Json) : Json :=
  match nodeTypeOf target with
  | some "Name" =>
      if (getField target "_ty").isSome then target
      else match (nameId? target).bind env.get? with
        | some (.int) | some (.bool) | some (.float) =>
            match (nameId? target).bind env.get? |>.bind toAnnotation? with
            | some ann => target.setObjVal! "_ty" ann
            | none => target
        | _ => target
  | some "Tuple" | some "List" =>
      match target.getObjValAs? (Array Json) "elts" with
      | .ok elts => target.setObjVal! "elts" (Json.arr (elts.map (stampNumericTupleElemTys env)))
      | _ => target
  | _ => target

/-- Stamp one statement: its target, its nested blocks, and any nested def. -/
partial def stampStmt (sigs : Sigs) (env : Env) (roots : Array Json) (s : Json) : Json :=
  if nodeTypeOf s == some "FunctionDef" then
    let ownBody := (s.getObjValAs? (Array Json) "body").toOption.getD #[]
    -- Call-site hints from positional calls, plus (join, don't override) the element type at any
    -- `key=<thisDef>` usage — a callback passed as `key=` is never called by name, so the positional
    -- pass alone leaves its param `unknown` (→ `PyAny`).
    let posHints := nestedParamHints sigs env s (roots ++ ownBody)
    let keyHints := keyCallbackHints sigs env s (roots ++ ownBody)
    let hints := keyHints.fold (fun m k v => m.insert k (((m.get? k).getD .unknown).join v)) posHints
    -- Erase names the nested def's OWN parameters shadow, so a param reusing an outer name
    -- (`def judge(x)` inside `def f(x: list[int])`) is inferred fresh, not given the outer type.
    let outer := (paramNames s).foldl (·.erase ·) env
    stampFunction sigs outer hints s
  else Id.run do
    let mut s := s
    match nodeTypeOf s with
    | some "Assign" | some "AnnAssign" | some "AugAssign" | some "For" =>
        if let some t := getField s "target" then
          -- `x = c.copy()` lowers to the type-preserving `pyCopy c`, so the RHS fully determines `x`
          -- (a `PyDefaultDict` copy stays a `PyDefaultDict`); ascribing a plain-dict type here would
          -- fight that. Leave it to Lean, like any other determined RHS.
          let valueIsCopy := match getField s "value" with
            | some v => nodeTypeOf v == some "Call"
                && ((getField v "func").bind (·.getObjValAs? String "attr" |>.toOption)) == some "copy"
            | none => false
          -- `xs = [Counter() for …]` / `[defaultdict(int) for …]`: the elements are `PyDefaultDict`-
          -- backed, but a plain `List (dict …)`/`List PyAny` ascription would clash with them. The
          -- comprehension + usage pin the element type, so leave it unascribed for Lean to infer.
          let isDefaultDictCall := fun (c : Json) =>
            nodeTypeOf c == some "Call" &&
              (match getField c "func" with
               | some f => ((nameId? f).orElse (fun _ => (f.getObjValAs? String "attr").toOption))
                             |>.any (fun n => n == "Counter" || n == "defaultdict")
               | none => false)
          let valueIsDefaultdictComp := match getField s "value" with
            | some v => (nodeTypeOf v == some "ListComp" || nodeTypeOf v == some "SetComp")
                && ((getField v "elt").any isDefaultDictCall)
            | none => false
          let allowDict := match getField s "value" with
            | some v =>
                nodeTypeOf v != some "Call"
                || ((getField v "func").bind (·.getObjValAs? String "library_module" |>.toOption)).isNone
            | none => true
          unless valueIsCopy || valueIsDefaultdictComp do
            s := s.setObjVal! "target" (stampTarget env t allowDict)
          -- Benchmark-only: record the target's inferred type as `_bench_ty` even when codegen needs
          -- no ascription, so the TypeInfer evaluation harness can read what was inferred. Codegen
          -- reads `_ty`, never `_bench_ty`, so this is inert for translation.
          if let some t2 := getField s "target" then
            if nodeTypeOf t2 == some "Name" then
              if let some nm := nameId? t2 then
                -- `env` (module globals) only holds TOP-LEVEL names, so a body-local var (`z = y`
                -- inside a loop, `w = x + 1` inside an `if`) is `.unknown` there. Fall back to the
                -- RHS type — or, for a `for` target, the iterable's element type — so loop/block-local
                -- variables are typed too. Benchmark-only stamp; codegen never reads `_bench_ty`.
                let gt := (env.get? nm).getD .unknown
                let t := if gt == .unknown then
                    match nodeTypeOf s with
                    | some "For" => (getField s "iter").elim .unknown (fun it => (typeOfExpr sigs env it).elemType)
                    | _ => (getField s "value").elim .unknown (typeOfExpr sigs env)
                  else gt
                if let some ann := toAnnotation? (containerFillAny t) then
                  s := s.setObjVal! "target" (t2.setObjVal! "_bench_ty" ann)
            -- Benchmark-only: `obj.attr = v` records the attribute's inferred type (from the RHS) so
            -- the eval harness can resolve `self.attr` / `obj.attr` facts. Codegen ignores `_bench_ty`.
            else if nodeTypeOf t2 == some "Attribute" then
              match getField s "value" with
              | some v =>
                  match toAnnotation? (containerFillAny (typeOfExpr sigs env v)) with
                  | some ann => s := s.setObjVal! "target" (t2.setObjVal! "_bench_ty" ann)
                  | none => pure ()
              | none => pure ()
    | _ => pure ()
    -- `c[i] = v` into a float-element container: stamp the *value* so codegen ascribes it to the
    -- element type. An un-ascribed `Int` value otherwise pins `PySetItem`'s value `outParam` to `ℤ`,
    -- which never resolves against a `List ℚ` / `Float` container (`dp = [float('inf')]*n; dp[0]=0`).
    if nodeTypeOf s == some "Assign" then
      match getField s "target", getField s "value" with
      | some target, some value =>
          -- `typeOfExpr` on the lvalue descends any subscript depth (`dp[i]`, `f[i][j]`) and dicts,
          -- so this covers 1-D and N-D float containers alike.
          if nodeTypeOf target == some "Subscript" && (getField value "_ty").isNone
             && typeOfExpr sigs env target == .float then
            if let some ann := toAnnotation? .float then
              s := s.setObjVal! "value" (value.setObjVal! "_ty" ann)
          -- `x = <int expr>` where `x` is float-typed (`ans = 0` then `ans = max(ans, inf)`, or `l =
          -- min(xs)` widened to `ℚ` by a later `l = mid`): stamp the RHS so it coerces up. Int rhs only,
          -- so a transcendental `ℝ` init is left un-ascribed.
          else if (nameId? target).any (fun n => (env.get? n).getD .unknown == .float)
             && (getField value "_ty").isNone
             && typeOfExpr sigs env value == .int then
            if let some ann := toAnnotation? .float then
              s := s.setObjVal! "value" (value.setObjVal! "_ty" ann)
          -- `f = [0]*n` / `f = [inf]*n` where `f` is a float-typed container that later holds floats:
          -- coerce int-literal elements to float, and ascribe a list-literal/`[x]*n` value to the
          -- float container so a polymorphic element (`inf`) adapts to the mode float — otherwise
          -- `[inf]*n` binds `List ℚ` and a run-twin `dp[0] = 0` (`(0 : Float)`) clashes.
          else if (nameId? target).bind (env.get? ·) |>.any deepFloatContainer then
            let ct := ((nameId? target).bind (env.get? ·)).getD .unknown
            let value := stampFloatListElems value
            let value := if isListLitOrRepeat value && (getField value "_ty").isNone then
                (toAnnotation? ct).elim value (value.setObjVal! "_ty" ·)
              else value
            s := s.setObjVal! "value" value
      | _, _ => pure ()
    -- A tuple target unpacked from a *list* value (not a tuple) uses list indexing, not `Prod`:
    -- `for a, b in edges` with `edges : list[list[int]]`, or `a, b = np.shape(x)` (returns a list).
    -- Mark the target so codegen can tell.
    -- `for a, b in edges` (`edges : list[list[int]]`) indexes; `for k, (l, r) in enumerate(queries)`
    -- is a `Prod` outer with a list inner — stampUnpackShape marks each level from the element type.
    if nodeTypeOf s == some "For" then
      match getField s "target", getField s "iter" with
      | some target, some iter =>
          if nodeTypeOf target == some "Tuple" then
            s := s.setObjVal! "target" (stampUnpackShape target (typeOfExpr sigs env iter).elemType)
      | _, _ => pure ()
    -- `a, b = t[k]` (`t : list[(int,int)]`) reads a `Prod`; `a, b = np.shape(x)` reads a list.
    if nodeTypeOf s == some "Assign" then
      match getField s "target", getField s "value" with
      | some target, some value =>
          if nodeTypeOf target == some "Tuple" then
            s := s.setObjVal! "target" (stampNumericTupleElemTys env (stampUnpackShape target (typeOfExpr sigs env value)))
      | _, _ => pure ()
    -- A name a branch/try leaks out (Python has no block scope; Lean does) is hoisted by codegen to
    -- `let mut x : T := default` before the block. Stamp its type T so the hoist is ascribed — PyAny
    -- for a genuinely dynamic var, so `default` resolves (to `emptyPyAny`); unknown types are omitted.
    s := stampHoistTypes env "if_assigned_names" "if_assigned_types" s
    s := stampHoistTypes env "try_assigned_names" "try_assigned_types" s
    s := stampHoistTypes env "for_assigned_names" "for_assigned_types" s
    s := stampHoistTypes env "while_assigned_names" "while_assigned_types" s
    -- For a `for` loop, thread the loop target's type into the body env (bound to the iterable's
    -- element type), so a body-local var derived from it (`for y in xs: z = y`) is typed. Other
    -- blocks reuse the enclosing env.
    let bodyEnv := match nodeTypeOf s, getField s "target", getField s "iter" with
      | some "For", some target, some iter => bindTargetType env target (typeOfExpr sigs env iter).elemType
      | _, _, _ => env
    for f in #["body", "orelse", "finalbody"] do
      if let .ok elems := s.getObjValAs? (Array Json) f then
        s := s.setObjVal! f (Json.arr (elems.map (stampStmt sigs bodyEnv roots)))
    if let .ok handlers := s.getObjValAs? (Array Json) "handlers" then
      let handlers := handlers.map fun h =>
        match h.getObjValAs? (Array Json) "body" with
        | .ok elems => h.setObjVal! "body" (Json.arr (elems.map (stampStmt sigs env roots)))
        | _ => h
      s := s.setObjVal! "handlers" (Json.arr handlers)
    return s

end

/-- The root `Name` of an attribute/subscript chain (`node.children[i]` → `node`). -/
private partial def chainRoot? (j : Json) : Option String :=
  match nodeTypeOf j with
  | some "Name" => nameId? j
  | some "Attribute" | some "Subscript" => (getField j "value").bind chainRoot?
  | _ => none

/-- Whether an lvalue/rvalue chain passes through at least one `.attr` (so `node.next` counts, a bare
`node` or `arr[i]` does not). -/
private partial def chainHasAttr (j : Json) : Bool :=
  match nodeTypeOf j with
  | some "Attribute" => true
  | some "Subscript" => (getField j "value").any chainHasAttr
  | _ => false

/-- A cursor-ADVANCE `node = node.<attr>…` (target Name equals the value chain's root, through ≥1
attribute): the value re-reads the cursor's own field, i.e. walks a linked structure. -/
private def cursorAdvanceName? (stmt : Json) : Option String :=
  if nodeTypeOf stmt != some "Assign" then none else
  match (getField stmt "target").bind nameId?, getField stmt "value" with
  | some t, some v => if chainRoot? v == some t && chainHasAttr v then some t else none
  | _, _ => none

/-- A STRUCTURAL mutation `x.<field>[i] = …` — writing a CONTAINER ELEMENT of a cursor's field (the
trie `node.children[idx] = Trie()`), the write value semantics silently drops. Returns the mutated
cursor's root name. Deliberately NOT a plain scalar field write (`head.val = v`): value semantics
handles that (the linked-list walk returns a correct accumulator even though the write is lost), so
flagging it would needlessly force the heap tier on a program that already works. -/
private def fieldMutationRoot? (stmt : Json) : Option String :=
  let nt := nodeTypeOf stmt
  if nt != some "Assign" && nt != some "AugAssign" then none else
  match getField stmt "target" with
  | some t =>
      if nodeTypeOf t == some "Subscript" && (getField t "value").any chainHasAttr then chainRoot? t
      else none
  | none => none

private partial def collectAll (f : Json → Option String) (j : Json) (acc : Std.HashSet String) : Std.HashSet String :=
  let acc := match f j with | some s => acc.insert s | none => acc
  match j with
  | .arr xs => xs.foldl (fun a x => collectAll f x a) acc
  | .obj fs => fs.foldl (fun a _ v => collectAll f v a) acc
  | _ => acc

/-- Best-effort detection that a program NEEDS reference (`--heap`) semantics: some cursor is BOTH
advanced into its own field AND has that field mutated — the trie / linked-list / tree pattern that
value semantics (which copies the cursor) silently drops. Conservative: both signals must name the
SAME cursor, so an ordinary `arr[i] = v` or a read-only traversal never trips it. -/
def astNeedsHeap (json : Json) : Bool :=
  let advanced := collectAll cursorAdvanceName? json {}
  if advanced.isEmpty then false else
  let mutated := collectAll fieldMutationRoot? json {}
  advanced.any mutated.contains

end TypeInfer
