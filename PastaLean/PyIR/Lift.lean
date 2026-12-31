import PastaLean.PyGens.Calls.CallExpr

/-!
# `Lift` — PastaLean-generated Lean source back into the JSON IR

The front half of a decompiler: `liftModule` parses a `.lean` file that PastaLean itself emitted and
rebuilds the JSON IR (`src/transpile/node_visitor.py` is the authoritative spelling of every node).
An unparser turns that IR back into Python, so a user who kept only the `.lean` can recover the
program; the IR is ephemeral, so requiring a saved one would be useless to them.

Parsing is Lean's own: `Parser.parseCommand` over the backend environment, which has PastaLean's
notation (`+ₚ`, `c⦋i⦌`, …) in its token table. Nothing is elaborated — the surface shape IS the
information, and an `Expr` would have erased the very notation the Python is read off.

**The grammar recognised is PastaLean's own output, not arbitrary Lean.** Anything else is an
`Except.error` naming the construct: a refusal is a good outcome, a plausible-looking wrong lift is
not.

## Covered

Top-level `def`s (curried `fun` parameters, `optParam` defaults, return types), `let`/`let mut`/
rebind, `for`/`while`/`if`/`break`/`continue`/`return`, `try`/`catch` and `throw`, `have`-as-assert,
arithmetic, comparison and boolean operators, subscripts and slices, list/dict/set/tuple literals,
f-strings, lambdas, builtin calls, method calls, library members, and the mutation threading
(`xs := pyAppend xs v` ← `xs.append(v)`, `(value, rest)` pop pairs, threaded return tuples).

Classes (`structInst`), `match` statements, and a lambda that destructures a tuple parameter (which
Python 3 cannot express at all) are not covered and say so.

## What is deliberately lost

Code generation is lossy and this does not pretend otherwise.

* A comprehension that desugared to a loop comes back as a loop; a generator that was materialised
  into a list comes back as a list.
* SSA names (`x'v1`) and generated bindings (`p'_ret_1`, `p'_thread_t1`) are not Python identifiers.
  They are emitted verbatim; legalising them is the unparser's job.
* `(u, (i, (d, s)))` may have been `(u, i, d, s)` in Python. It comes back right-nested.
* A zero-argument `def f(): return e` and a module-level `f = e` both generate `def f := e`. A bare
  expression body is read as the assignment; only a `do`/`let`/`show` body is read as a function.
* Hoisted `let mut v : T := default` bindings and `let mut p := p` parameter threading have no
  Python counterpart and are dropped.
* `'rn` runnable twins duplicate the provable ones, so only the provable twin is lifted.
* `@[spec]` / `@[taste_ingr]` attributes and the generated `_spec` / `_correct` theorems are proof
  obligations, not Python, and are skipped entirely.
* Comments are parser trivia and do not survive.
* Statements carry no `_line`/`_col`; nothing downstream of the IR reads them.
-/

open Lean

namespace PastaLean.PyIR

/-! ## IR constructors -/

private def node (ty : String) (fields : List (String × Json)) : Json :=
  Json.mkObj (("node_type", Json.str ty) :: fields)

private def nameNode (id : String) : Json := node "Name" [("id", .str id)]

private def constNode (v : Json) : Json := node "Constant" [("value", v)]

private def noneNode : Json := constNode .null

private def attrNode (recv : Json) (attr : String) : Json :=
  node "Attribute" [("value", recv), ("attr", .str attr)]

private def callNodeK (fn : Json) (args : Array Json) (kw : Json) : Json :=
  node "Call" [("func", fn), ("args", .arr args), ("keywords", kw)]

private def callNode (fn : Json) (args : Array Json) : Json :=
  callNodeK fn args (Json.mkObj [])

private def methodCall (recv : Json) (attr : String) (args : Array Json) : Json :=
  callNode (attrNode recv attr) args

private def exprStmt (e : Json) : Json := node "Expr" [("value", e)]

private def subscriptNode (recv slice : Json) : Json :=
  node "Subscript" [("value", recv), ("slice", slice)]

private def assignNode (target value : Json) : Json :=
  node "Assign" [("target", target), ("value", value)]

private def binOpNode (op : String) (l r : Json) : Json :=
  node "BinOp" [("op", .str op), ("left", l), ("right", r)]

private def compareNode (op : String) (l r : Json) : Json :=
  node "Compare" [("op", .str op), ("left", l), ("right", r)]

/-- A `list[int]`-style annotation, in the shape `TypeInfer.toAnnotation?` writes. -/
private def annSub (container : String) (args : List Json) : Json :=
  let slice := match args with
    | [a] => a
    | _ => node "Tuple" [("elts", .arr args.toArray)]
  node "Subscript" [("value", nameNode container), ("slice", slice)]

/-! ## Reverse dispatch tables

Every runtime-function spelling is read back out of the table that produced it, so none of them is
retyped here and drift shows up as a missing inverse rather than as a wrong lift. -/

private def lastComp : Name → String
  | .str _ s => s
  | n => n.toString

/--
The domain of `pythonMethodMap?`, which is a `match` and so cannot be enumerated. Only the Python
spellings live here; every runtime name comes from the table itself.

The inverse is NOT injective: `pyIsDecimal` is the target of `isdigit`, `isdecimal` and `isnumeric`,
and `pyIsAlphanum` of `isalnum` and `isalphanum`. The preferred spelling is listed first and the
first insertion wins.
-/
private def pythonMethodNames : List String :=
  [ "isdigit", "isalnum",
    "split", "splitlines", "join", "replace", "strip", "lstrip", "rstrip", "rfind", "zfill",
    "startswith", "endswith", "lower", "upper", "islower", "isupper", "isalpha", "isdecimal",
    "isnumeric", "isalphanum", "isspace", "partition", "capitalize", "title", "swapcase",
    "casefold", "removeprefix", "removesuffix", "rjust", "ljust", "center",
    "append", "appendleft", "extend", "extendleft", "reverse", "copy",
    "union", "intersection", "difference", "symmetric_difference", "issubset", "issuperset",
    "isdisjoint",
    "items", "keys", "values", "most_common", "elements",
    "bit_length", "bit_count", "__len__",
    "clear", "update", "encode", "decode", "pop", "count", "find", "index" ]

/-- The domain of `pythonBuiltinMap?`, for the same reason. -/
private def pythonBuiltinNames : List String :=
  [ "len", "sorted", "zip", "enumerate", "sum", "min", "max", "bool", "any", "all", "abs", "bin",
    "hex", "oct", "divmod", "reversed", "chr", "ord", "pow", "set", "dict", "int", "str", "repr",
    -- `list` before `tuple`: both lower to `pyList`, and `list` is the safer inverse.
    "float", "list", "tuple", "map", "filter", "type", "eval" ]

private def insertFirst (m : Std.HashMap String String) (k v : String) : Std.HashMap String String :=
  if m.contains k then m else m.insert k v

private def methodInverse : Std.HashMap String String :=
  pythonMethodNames.foldl (init := ({} : Std.HashMap String String)) fun m attr =>
    match pythonMethodMap? attr with
    | some fn => insertFirst m (lastComp fn) attr
    | none => m

private def builtinInverse : Std.HashMap String String :=
  pythonBuiltinNames.foldl (init := ({} : Std.HashMap String String)) fun m b =>
    match pythonBuiltinMap? b with
    | some fn => insertFirst m (lastComp fn) b
    | none => m

/-- `xs := pyAppend xs x` ← `xs.append(x)`: the rebuild each in-place mutator lowers to. Both halves
come from existing tables (`Libraries.builtinMutatorNames` × `statementMutatorRebuild?`). -/
private def mutatorInverse : Std.HashMap String String :=
  let base := Libraries.builtinMutatorNames.foldl (init := ({} : Std.HashMap String String))
    fun m attr =>
      match statementMutatorRebuild? attr with
      | some fn => insertFirst m (lastComp fn) attr
      | none => m
  -- `d.pop(key)` on a dict receiver is routed to this rebuild by `CallExpr`, not by any table.
  insertFirst base "pyDictKeyPopRest" "pop"

/-- The `(value, rest)` split of a value-and-mutate method, inverted: `pyPopValue ↦ pop` keyed by the
value function (`.1`) and `pyPopRest ↦ pop` keyed by the rest function (`.2`). -/
private def pairedInverse : Std.HashMap String String × Std.HashMap String String :=
  Libraries.builtinMutatorNames.foldl
    (init := (({}, {}) : Std.HashMap String String × Std.HashMap String String))
    fun maps attr =>
      match Libraries.builtinMutator? attr with
      | some bm =>
          if bm.paired then
            -- `valueAndMutateMethod?` is keyed by the PYTHON call's argument count, which is not
            -- `arities` (that counts the statement form): `d.pop(k, default)` takes two.
            (List.range 4).foldl (init := maps) fun (vm, rm) argc =>
              match valueAndMutateMethod? attr argc with
              | some (vf, rf, _) =>
                  (insertFirst vm (lastComp vf) attr, insertFirst rm (lastComp rf) attr)
              | none => (vm, rm)
          else maps
      | none => maps

/-- The value half of a value-and-mutate pair. `pyGetD` is both `setdefault`'s value function and
the whole of `d.get(k, default)`; standing alone it is the latter, so it is overridden here and the
`setdefault` reading is recovered only by the paired lookahead in `liftStmt`. -/
private def valueFnInverse : Std.HashMap String String :=
  ((pairedInverse.1.insert "pyGetD" "get").insert "pyGetOpt?" "get").insert
    "pyDictKeyPopValue" "pop"

private def restFnInverse : Std.HashMap String String := pairedInverse.2

/-- `Libraries.itertools.pyPairwise` ← `itertools.pairwise`. `libraryMemberTable` is deliberately a
list rather than a `match`, so the whole inverse is derived. -/
private def libraryInverse : Std.HashMap String (String × String) :=
  Libraries.libraryMemberTable.foldl (init := ({} : Std.HashMap String (String × String)))
    fun m (modName, members) =>
      members.foldl (init := m) fun m (member, fn) =>
        let k := lastComp fn
        if m.contains k then m else m.insert k (modName, member)

/-! ## Syntax plumbing -/

private def isKind (t : Syntax) (k : SyntaxNodeKind) : Bool := t.isOfKind k

private def identName? (t : Syntax) : Option String :=
  if t.isIdent then some t.getId.toString else none

/-- Head and arguments of an application; `Term.app` is already flat. -/
private def appParts? (t : Syntax) : Option (Syntax × Array Syntax) :=
  if isKind t ``Lean.Parser.Term.app then some (t[0], t[1].getArgs) else none

/-- An application whose head is a constant, keyed by that constant's last component — generated
code writes `PastaLean.pyAppend`, `pyAppend` and `Libraries.x.pyY` interchangeably. -/
private def runtimeApp? (t : Syntax) : Option (String × Array Syntax) := do
  let (f, args) ← appParts? t
  guard f.isIdent
  return (lastComp f.getId, args)

/-- As `runtimeApp?`, but keeping the head's full name: a qualified head that matches no table is
Lean scaffolding, and lifting it as a Python call by its last component would be a silent lie. -/
private def qualifiedApp? (t : Syntax) : Option Bool := do
  let (f, _) ← appParts? t
  guard f.isIdent
  return !f.getId.getPrefix.isAnonymous

/-- The elements of `(a, b, …)`; `()` has none. -/
private def tupleElems? (t : Syntax) : Option (Array Syntax) :=
  if isKind t ``Lean.Parser.Term.tuple then
    if t[1].getNumArgs == 0 then some #[] else some (#[t[1][0]] ++ t[1][2].getSepArgs)
  else none

private def rest (args : Array Syntax) : Array Syntax := args.extract 1 args.size

/-- The `doElem`s of a `doSeq`, in order. -/
private def doSeqItems (seq : Syntax) : Array Syntax :=
  let items :=
    if isKind seq ``Lean.Parser.Term.doSeqIndent then seq[0].getArgs
    else if isKind seq ``Lean.Parser.Term.doSeqBracketed then seq[1].getArgs
    else #[]
  if items.isEmpty then #[seq] else items.map (·[0])

/-- The type a `(e : T)` ascription carries, if the term is one. -/
private def ascribedType? (t : Syntax) : Option Syntax :=
  if isKind t ``Lean.Parser.Term.typeAscription && !t[3].getArgs.isEmpty then some t[3][0] else none

/-! ## Lean types → Python annotation nodes -/

private partial def liftType (t : Syntax) : Option Json := do
  if isKind t ``Lean.Parser.Term.paren then return ← liftType t[1]
  if let some name := identName? t then
    return match lastComp name.toName with
      | "Int" | "Nat" | "ℤ" | "ℕ" => nameNode "int"
      | "Bool" => nameNode "bool"
      | "String" => nameNode "str"
      | "Float" | "Rat" | "ℚ" => nameNode "float"
      | "Unit" => nameNode "None"
      | "PyAny" => nameNode "PyAny"
      | c => nameNode c
  if let `($a × $b) := (⟨t⟩ : Lean.Term) then
    return annSub "tuple" [← liftType a, ← liftType b]
  let (head, args) ← runtimeApp? t
  match head, args with
  | "List", #[e] | "Array", #[e] => return annSub "list" [← liftType e]
  | "Option", #[e] => return annSub "Optional" [← liftType e]
  | "PySet", #[e] => return annSub "set" [← liftType e]
  | "HashMap", #[k, v] => return annSub "dict" [← liftType k, ← liftType v]
  | _, _ => none

/-- Stamp an inferred type onto a target, in the shape `TypeInfer.stampTarget` uses. -/
private def withTy (target : Json) (ty : Option Syntax) : Json :=
  match ty.bind liftType with
  | some ann => target.setObjVal! "_ty" ann
  | none => target

/-! ## Parameters -/

/-- `fun (x : T) ↦ fun (y : U) ↦ body` → the binders and `body`. Matched on the node kind rather
than by quotation because the arrow is a `unicodeSymbol` whose spelling is preserved. -/
private partial def peelFun (t : Syntax) (acc : Array (String × Option Syntax)) :
    Except String (Array (String × Option Syntax) × Syntax) := do
  unless isKind t ``Lean.Parser.Term.fun && isKind t[1] ``Lean.Parser.Term.basicFun do
    return (acc, t)
  let mut acc := acc
  for b in t[1][0].getArgs do
    if isKind b ``Lean.Parser.Term.typeAscription then
      let some n := identName? b[1]
        | throw "lift: a lambda destructures its parameter, which Python 3 cannot express"
      acc := acc.push (n, if b[3].getNumArgs == 0 then none else some b[3][0])
    else if let some n := identName? b then
      acc := acc.push (n, none)
    else if tupleElems? b == some #[]
        || isKind b ``Lean.Parser.Term.implicitBinder
        || isKind b ``Lean.Parser.Term.instBinder then
      pure ()  -- `fun () ↦ …` is zero-argument; implicit and instance binders are Lean-only.
    else if (tupleElems? b).isSome then
      throw "lift: a lambda destructures a tuple parameter, which Python 3 cannot express"
    else
      throw s!"lift: unsupported lambda binder ({b.getKind})"
  peelFun t[1][3] acc

private def argNode (name : String) (ty : Option Syntax) : Json :=
  node "arg"
    [("arg", .str name), ("annotation", (ty.bind liftType).getD .null), ("type_comment", .null)]

private def argumentsNode (params : Array (String × Option Syntax)) (defaults : Array Json) :
    Json :=
  node "arguments"
    [("posonlyargs", .arr #[]),
     ("args", .arr (params.map fun (n, t) => argNode n t)),
     ("vararg", .null), ("kwonlyargs", .arr #[]), ("kw_defaults", .arr #[]),
     ("kwarg", .null), ("defaults", .arr defaults)]

/-! ## Expressions -/

mutual

private partial def liftArgs (args : Array Syntax) : Except String (Array Json) :=
  args.mapM liftTerm

/-- Positional arguments and the `keywords` object; `f (x := e)` is a Python keyword argument. -/
private partial def liftCallArgs (args : Array Syntax) : Except String (Array Json × Json) := do
  let mut pos : Array Json := #[]
  let mut kw : Array (String × Json) := #[]
  for a in args do
    if isKind a ``Lean.Parser.Term.namedArgument then
      kw := kw.push (a[1].getId.toString, ← liftTerm a[3])
    else
      pos := pos.push (← liftTerm a)
  return (pos, Json.mkObj kw.toList)

/-- `s!"a{b}c"` is a Python f-string: literal chunks and interpolated terms, in order. -/
private partial def liftInterpolated (str : Syntax) : Except String Json := do
  let mut values : Array Json := #[]
  for part in str.getArgs do
    match part.isInterpolatedStrLit? with
    | some chunk => unless chunk.isEmpty do values := values.push (constNode (.str chunk))
    | none => values := values.push (node "FormattedValue" [("value", ← liftTerm part)])
  return node "JoinedStr" [("values", .arr values)]

/-- `recv.attr(rest…)` from a runtime call whose first argument is the receiver. -/
private partial def liftRecvMethod (fn attr : String) (args : Array Syntax) :
    Except String Json := do
  let some recv := args[0]? | throw s!"lift: `{fn}` applied to no receiver"
  return methodCall (← liftTerm recv) attr (← liftArgs (rest args))

/-- One slice bound: generated code writes `(some e)` or `none`. -/
private partial def liftSliceBound (args : Array Syntax) (i : Nat) : Except String Json := do
  let some a := args[i]? | return .null
  match runtimeApp? a with
  | some ("some", inner) =>
      match inner[0]? with
      | some v => liftTerm v
      | none => return .null
  | _ => if identName? a == some "none" then return .null else liftTerm a

/-- A runtime application, resolved through the reverse tables. `qualified` says the head was
written with a namespace, which rules out its being a plain Python call. -/
private partial def liftRuntimeCall (fn : String) (args : Array Syntax) (qualified : Bool) :
    Except String Json := do
  match fn with
  | "pyUnsupported" =>
      throw "lift: the program contains `pyUnsupported` — that logic was never translated"
  -- Transparent wrappers: they carry Lean typing, not Python meaning.
  | "pyTruthy" | "pyPrintArg" | "decide" | "pyIter" =>
      let some a := args[0]? | throw s!"lift: `{fn}` applied to no argument"
      liftTerm a
  | "pyRange" => return callNode (nameNode "range") (← liftArgs args)
  | "pySortBy" | "pyMinBy" | "pyMaxBy" =>
      -- `pyMinBy f xs` ← `min(xs, key=f)`: the key comes first in Lean, last in Python.
      let b := if fn == "pySortBy" then "sorted" else if fn == "pyMinBy" then "min" else "max"
      let some key := args[0]? | throw s!"lift: `{fn}` applied to no key"
      return callNodeK (nameNode b) (← liftArgs (rest args))
        (Json.mkObj [("key", ← liftTerm key)])
  -- `pyListGetProof xs i h` is `xs[i]` carrying its in-bounds proof.
  | "pyListGetProof"
  | "pyGetItem" | "pyListGetItem" | "pyStringGetItem" =>
      let some recv := args[0]? | throw s!"lift: `{fn}` applied to no receiver"
      let some idx := args[1]? | throw s!"lift: `{fn}` applied to no index"
      return subscriptNode (← liftTerm recv) (← liftTerm idx)
  | "pySetFromList" =>
      let some lst := args[0]? | throw "lift: `pySetFromList` applied to no argument"
      match (⟨lst⟩ : Lean.Term) with
      | `([$elts,*]) => return node "Set" [("elts", .arr (← liftArgs elts.getElems))]
      | _ => return callNode (nameNode "set") (← liftArgs args)
  | "pyInputIO" | "pyInputProof" => return callNode (nameNode "input") (← liftArgs args)
  | "run" | "foldl" =>
      throw "lift: a top-level loop threaded through `List.foldl` — its `Id.run do` body has no \
             Python expression form"
  | "toString" =>
      let some a := args[0]? | throw "lift: `ToString.toString` applied to no argument"
      liftTerm a
  | "Raise" =>
      -- `PyException.Raise "ValueError" msg` is the exception `ValueError(msg)`.
      let some kind := args[0]? | throw "lift: `PyException.Raise` with no kind"
      let some k := kind.isStrLit? | throw "lift: `PyException.Raise` kind is not a literal"
      return callNode (nameNode k) (← liftArgs (rest args))
  | "pySlice" | "pyListSlice" | "pyStringSlice" =>
      let some recv := args[0]? | throw s!"lift: `{fn}` applied to no receiver"
      let slice := node "Slice"
        [("lower", ← liftSliceBound args 1), ("upper", ← liftSliceBound args 2),
         ("step", ← liftSliceBound args 3)]
      return subscriptNode (← liftTerm recv) slice
  | "pyPrintIO" | "pyPrintProof" =>
      -- `print(a, b)` is one list of `pyPrintArg`s; `sep`/`end` follow as extra positionals.
      let some lst := args[0]? | throw "lift: `print` with no argument list"
      match (⟨lst⟩ : Lean.Term) with
      | `([$elts,*]) => return callNode (nameNode "print") (← liftArgs elts.getElems)
      | _ => throw "lift: `print` argument is not a literal list"
  | "fst" | "snd" =>
      -- `Prod.fst p` projects the mutation-threading pair; as Python it is a tuple index.
      let some a := args[0]? | throw s!"lift: `Prod.{fn}` applied to no argument"
      return subscriptNode (← liftTerm a) (constNode (.num (if fn == "fst" then 0 else 1)))
  | "ofList" =>
      -- `Std.HashMap.ofList [(k, v), …]` is a dict literal.
      let some lst := args[0]? | throw "lift: `ofList` with no argument"
      match (⟨lst⟩ : Lean.Term) with
      | `([$elts,*]) =>
          let entries ← elts.getElems.mapM fun e =>
            match tupleElems? e with
            | some #[k, v] => do
                return Json.mkObj [("key", ← liftTerm k), ("value", ← liftTerm v)]
            | _ => throw "lift: dict-literal entry is not a key/value pair"
          return node "Dict" [("entries", .arr entries)]
      -- `Std.HashMap.ofList (pyItems a ++ pyItems b)`: a computed dict, i.e. `dict(pairs)`.
      | _ => return callNode (nameNode "dict") (← liftArgs args)
  | "pyListRepeat" | "pyStringRepeat" =>
      let some l := args[0]? | throw s!"lift: `{fn}` applied to too few arguments"
      let some r := args[1]? | throw s!"lift: `{fn}` applied to too few arguments"
      return binOpNode "mul" (← liftTerm l) (← liftTerm r)
  | "pyFloorDiv" | "pyTrueDiv" | "pyBitAnd" | "pyBitOr" | "pyBitXor" | "pyShiftLeft"
  | "pyShiftRight" =>
      let op := match fn with
        | "pyFloorDiv" => "floordiv" | "pyTrueDiv" => "div" | "pyBitAnd" => "bitand"
        | "pyBitOr" => "bitor" | "pyBitXor" => "bitxor" | "pyShiftLeft" => "lshift"
        | _ => "rshift"
      let some l := args[0]? | throw s!"lift: `{fn}` applied to too few arguments"
      let some r := args[1]? | throw s!"lift: `{fn}` applied to too few arguments"
      return binOpNode op (← liftTerm l) (← liftTerm r)
  | "pyContains" =>
      let some c := args[0]? | throw "lift: `pyContains` applied to too few arguments"
      let some x := args[1]? | throw "lift: `pyContains` applied to too few arguments"
      return compareNode "in" (← liftTerm x) (← liftTerm c)
  | "pyIsNone" =>
      let some x := args[0]? | throw "lift: `pyIsNone` applied to no argument"
      return compareNode "is" (← liftTerm x) noneNode
  | _ =>
      if let some b := builtinInverse[fn]? then
        let (pos, kw) ← liftCallArgs args
        return callNodeK (nameNode b) pos kw
      else if let some m := methodInverse[fn]? then
        liftRecvMethod fn m args
      else if let some m := valueFnInverse[fn]? then
        liftRecvMethod fn m args
      else if let some m := mutatorInverse[fn]? then
        liftRecvMethod fn m args
      else if let some (modName, member) := libraryInverse[fn]? then
        let (pos, kw) ← liftCallArgs args
        return callNodeK (attrNode (nameNode modName) member) pos kw
      -- The handful of Lean list/string combinators codegen emits directly. `List.filter`/`List.map`
      -- take their function first, exactly as Python's builtins do.
      else if qualified && (fn == "filter" || fn == "map") then
        return callNode (nameNode fn) (← liftArgs args)
      else if qualified && fn == "toList" then
        return callNode (nameNode "list") (← liftArgs args)
      else if qualified && fn == "append" then
        let some l := args[0]? | throw "lift: `append` applied to too few arguments"
        let some r := args[1]? | throw "lift: `append` applied to too few arguments"
        return binOpNode "add" (← liftTerm l) (← liftTerm r)
      else if qualified || fn.startsWith "py" || fn.startsWith "Py" then
        throw s!"lift: unrecognised runtime function `{fn}`"
      else
        -- A user function: a plain Python call.
        let (pos, kw) ← liftCallArgs args
        return callNodeK (nameNode fn) pos kw

private partial def liftTerm (t : Syntax) : Except String Json := do
  if let some n := t.isNatLit? then return constNode (.num (JsonNumber.fromNat n))
  if let some (m, neg, e) := t.isScientificLit? then
    return constNode (if neg then .num { mantissa := (m : Int), exponent := e }
                      else .num (JsonNumber.fromNat (m * 10 ^ e)))
  if let some s := t.isStrLit? then return constNode (.str s)
  if let some n := identName? t then
    let short := lastComp t.getId
    match short with
    | "true" | "True" => return constNode (.bool true)
    | "false" | "False" => return constNode (.bool false)
    | "none" | "default" | "emptyPyAny" => return noneNode
    | _ =>
      -- A builtin used as a first-class callable (`map(int, …)`) or a bare library constant
      -- (`math.pi`) keeps its Python spelling; anything else dotted is runtime scaffolding.
      if let some b := builtinInverse[short]? then return nameNode b
      if let some (modName, member) := libraryInverse[short]? then
        return attrNode (nameNode modName) member
      if n.contains '.' then throw s!"lift: unrecognised runtime constant `{n}`"
      return nameNode n
  if let some elems := tupleElems? t then
    -- `()` is the generated unit, not a Python empty tuple.
    if elems.isEmpty then return noneNode
    return node "Tuple" [("elts", .arr (← liftArgs elems))]
  -- `(← e)` awaits an effect in a value position, and a `doExpr` wrapper around a monadic bind:
  -- both are Lean's effect plumbing around an ordinary Python expression.
  if isKind t ``Lean.Parser.Term.nestedAction then return ← liftTerm t[1][0]
  if isKind t ``Lean.Parser.Term.doExpr then return ← liftTerm t[0]
  if isKind t `termS!_ then return ← liftInterpolated t[1]
  if isKind t ``Lean.Parser.Term.proj then
    -- `p.1` / `p.2`: the mutation-threading projection, i.e. a 0-based tuple index.
    let field := if t[2].isIdent then t[2].getId.toString else t[2][0].getAtomVal
    let idx := if field == "2" || field == "snd" then 1 else 0
    return subscriptNode (← liftTerm t[0]) (constNode (.num (JsonNumber.fromNat idx)))
  if isKind t ``Lean.Parser.Term.fun then
    let (params, body) ← peelFun t #[]
    return node "Lambda" [("args", argumentsNode params #[]), ("body", ← liftTerm body)]
  match (⟨t⟩ : Lean.Term) with
  | `(($e : $_)) => liftTerm e
  | `(($e)) => liftTerm e
  | `([$elts,*]) => return node "List" [("elts", .arr (← liftArgs elts.getElems))]
  | `($c⦋$i⦌) => return subscriptNode (← liftTerm c) (← liftTerm i)
  | `($a +ₚ $b) => return binOpNode "add" (← liftTerm a) (← liftTerm b)
  | `($a ++ $b) => return binOpNode "add" (← liftTerm a) (← liftTerm b)
  | `($a -ₚ $b) => return binOpNode "sub" (← liftTerm a) (← liftTerm b)
  | `($a *ₚ $b) => return binOpNode "mul" (← liftTerm a) (← liftTerm b)
  | `($a /ₚ $b) => return binOpNode "div" (← liftTerm a) (← liftTerm b)
  | `($a %ₚ $b) => return binOpNode "mod" (← liftTerm a) (← liftTerm b)
  | `($a ^ₚ $b) => return binOpNode "pow" (← liftTerm a) (← liftTerm b)
  | `($a = $b) => return compareNode "eq" (← liftTerm a) (← liftTerm b)
  | `($a == $b) => return compareNode "eq" (← liftTerm a) (← liftTerm b)
  | `($a ≠ $b) => return compareNode "ne" (← liftTerm a) (← liftTerm b)
  | `($a != $b) => return compareNode "ne" (← liftTerm a) (← liftTerm b)
  | `($a < $b) => return compareNode "lt" (← liftTerm a) (← liftTerm b)
  | `($a > $b) => return compareNode "gt" (← liftTerm a) (← liftTerm b)
  | `($a ≤ $b) => return compareNode "le" (← liftTerm a) (← liftTerm b)
  | `($a ≥ $b) => return compareNode "ge" (← liftTerm a) (← liftTerm b)
  | `($a ∧ $b) => return node "BoolOp" [("op", .str "and"), ("values", .arr #[← liftTerm a, ← liftTerm b])]
  | `($a && $b) => return node "BoolOp" [("op", .str "and"), ("values", .arr #[← liftTerm a, ← liftTerm b])]
  | `($a ∨ $b) => return node "BoolOp" [("op", .str "or"), ("values", .arr #[← liftTerm a, ← liftTerm b])]
  | `($a || $b) => return node "BoolOp" [("op", .str "or"), ("values", .arr #[← liftTerm a, ← liftTerm b])]
  | `(!$a) => return node "UnaryOp" [("op", .str "not"), ("operand", ← liftTerm a)]
  | `(¬$a) => return node "UnaryOp" [("op", .str "not"), ("operand", ← liftTerm a)]
  | `(-$a) => return node "UnaryOp" [("op", .str "neg"), ("operand", ← liftTerm a)]
  | `(if $c then $a else $b) =>
      return node "IfExp" [("test", ← liftTerm c), ("body", ← liftTerm a), ("orelse", ← liftTerm b)]
  | _ =>
    if let some (fn, args) := runtimeApp? t then
      liftRuntimeCall fn args ((qualifiedApp? t).getD false)
    else if let some (f, args) := appParts? t then
      -- A call through a non-constant head: a parameter holding a function, say.
      return callNode (← liftTerm f) (← liftArgs args)
    else
      throw s!"lift: unsupported expression ({t.getKind})"

end

/-! ## Statements -/

/-- `xs := pyAppend xs v` is Python's `xs.append(v)`, whose value is `None` — lifting it as an
assignment would silently mean something else. The shape recognised here is a rebind of `v` to a
mutator applied to `v` itself, which becomes a bare expression statement. -/
private def mutatorRebind? (lhs : String) (rhs : Syntax) : Option (Except String Json) := do
  let (fn, args) ← runtimeApp? rhs
  let attr ← mutatorInverse[fn]? <|> restFnInverse[fn]?
  let recv ← args[0]?
  guard (identName? recv == some lhs)
  let body : Except String Json := do
    return exprStmt (methodCall (nameNode lhs) attr (← liftArgs (rest args)))
  return body

/-- `d := pySetItem d k v` is `d[k] = v`. -/
private def setItemRebind? (lhs : String) (rhs : Syntax) : Option (Except String Json) := do
  let (fn, args) ← runtimeApp? rhs
  guard (fn == "pySetItem")
  guard (identName? (← args[0]?) == some lhs)
  let k ← args[1]?
  let v ← args[2]?
  let body : Except String Json := do
    return assignNode (subscriptNode (nameNode lhs) (← liftTerm k)) (← liftTerm v)
  return body

/-- `xs := pyDelItem xs i` is `del xs[i]`. -/
private def delItemRebind? (lhs : String) (rhs : Syntax) : Option (Except String Json) := do
  let (fn, args) ← runtimeApp? rhs
  guard (fn == "pyDelItem")
  guard (identName? (← args[0]?) == some lhs)
  let k ← args[1]?
  let body : Except String Json := do
    return node "Delete" [("targets", .arr #[subscriptNode (nameNode lhs) (← liftTerm k)])]
  return body

/-- The `(value, rest)` split of `y = d.pop(k)`: `let y := pyDictPopValue d k` followed by
`d := pyDictPopRest d k`. Rejoins the two when they line up on the same receiver. -/
private def pairedValueRest? (target : Json) (value : Syntax) (next : Option Syntax) :
    Option (Except String Json) := do
  let (vfn, vargs) ← runtimeApp? value
  let attr ← pairedInverse.1[vfn]?
  let recvName ← identName? (← vargs[0]?)
  let nx ← next
  let `(doElem| $lhs:ident := $rhs) := (⟨nx⟩ : TSyntax `doElem) | none
  guard (lhs.getId.toString == recvName)
  let (rfn, rargs) ← runtimeApp? rhs
  guard (restFnInverse[rfn]? == some attr)
  guard (identName? (← rargs[0]?) == some recvName)
  let body : Except String Json := do
    return assignNode target (methodCall (nameNode recvName) attr (← liftArgs (rest vargs)))
  return body

/-- The condition of an inline `assert`, which codegen emits as `have h : P := by …`. The `letDecl`
sits at a different index in `Term.have` and `Term.doHave`, so the caller passes it. -/
private def assertOfHave (decl : Syntax) : Except String Json := do
  let inner := decl[0]
  unless isKind inner ``Lean.Parser.Term.letIdDecl && inner[2].getNumArgs > 0 do
    throw "lift: a `have` with no stated proposition"
  return node "Assert" [("test", ← liftTerm inner[2][0][1]), ("msg", .null)]

/-- `throw (PyException.Raise "ValueError" msg)` ← `raise ValueError(msg)`; `throw caught` ← a bare
`raise`. -/
private def raiseOf? (t : Syntax) : Option (Except String Json) := do
  let (fn, args) ← runtimeApp? t
  guard (fn == "throw")
  let e ← args[0]?
  -- Re-raising the caught variable is Python's argument-less `raise`.
  if (identName? e).isSome then return .ok (node "Raise" [("exc", .null), ("cause", .null)])
  return do return node "Raise" [("exc", ← liftTerm e), ("cause", .null)]

/-- Is this statement the `throw caught` that closes a generated `catch` chain? -/
private def isReraise (var : String) (s : Syntax) : Bool :=
  isKind s ``Lean.Parser.Term.doExpr &&
    match runtimeApp? s[0] with
    | some ("throw", args) => (args[0]?.bind identName?) == some var
    | _ => false

/-- The `doSeq` of a generated `((do …) : PyProofM _)` wrapper, which hoists an effectful expression
into a statement position and has no Python of its own. -/
private partial def nestedBlock? (t : Syntax) : Option Syntax :=
  if isKind t ``Lean.Parser.Term.doExpr then nestedBlock? t[0]
  else if isKind t ``Lean.Parser.Term.paren || isKind t ``Lean.Parser.Term.typeAscription then
    nestedBlock? t[1]
  else if isKind t ``Lean.Parser.Term.do then some t[1]
  else none

/-- Statements spliced in from such a wrapper: its closing `return r`, where `r` is the name the
previous statement bound, is the wrapper's value, not a Python `return`. -/
private def spliceBlock (stmts : Array Json) : Except String (Array Json) := do
  let some last := stmts[stmts.size - 1]? | return stmts
  let some prev := stmts[stmts.size - 2]? | return stmts
  unless jsonNodeType? last == some "Return" && jsonNodeType? prev == some "Assign" do
    return stmts
  let bound := (prev.getObjVal? "target").toOption.bind (·.getObjValAs? String "id" |>.toOption)
  let returned := (last.getObjVal? "value").toOption.bind (·.getObjValAs? String "id" |>.toOption)
  unless bound.isSome && bound == returned do return stmts
  let .ok value := prev.getObjVal? "value" | return stmts
  return stmts.extract 0 (stmts.size - 2) |>.push (exprStmt value)

/-- The parts of a `doIf`: its condition, its `then` sequence, and its `else` sequence. -/
private def doIfParts? (s : Syntax) : Option (Syntax × Syntax × Option Syntax) :=
  if isKind s ``Lean.Parser.Term.doIf then
    some (s[1][1], s[3], if s[5].getNumArgs == 0 then none else some s[5][1])
  else none

/-- An assignment / loop target: a name, `_`, a tuple of those, or a subscript. -/
private partial def liftTarget (t : Syntax) : Except String Json := do
  if isKind t ``Lean.Parser.Term.hole then return nameNode "_"
  if let some n := identName? t then return nameNode n
  if let some elems := tupleElems? t then
    return node "Tuple" [("elts", .arr (← elems.mapM liftTarget))]
  if isKind t ``Lean.Parser.Term.paren then return ← liftTarget t[1]
  liftTerm t

mutual

private partial def liftDoSeq (seq : Syntax) : Except String (Array Json) :=
  liftStmts (doSeqItems seq).toList

/-- Lift a statement list, with one statement of lookahead for the value-and-mutate pairs. -/
private partial def liftStmts : List Syntax → Except String (Array Json)
  | [] => return #[]
  | s :: tail => do
      let (stmts, consumed) ← liftStmt s tail.head?
      return stmts ++ (← liftStmts (if consumed then tail.tail else tail))

/--
The `except` clauses of a `try`. Codegen lowers them to one `catch caught => …` whose body tests the
kind with `pyExcIsA` and re-raises in the final `else`, so that chain is unwound back into handlers.
A body shape it does not recognise becomes one bare `except:`.
-/
private partial def liftHandlers (var : String) (seq : Syntax) : Except String (Array Json) := do
  let items := doSeqItems seq
  let bare : Except String (Array Json) := do
    return #[node "ExceptHandler" [("type", .null), ("name", .null),
      ("body", .arr (← liftStmts items.toList))]]
  let #[only] := items | bare
  if isReraise var only then return #[]
  let some (cond, th, el) := doIfParts? only | bare
  let some ("pyExcIsA", condArgs) := runtimeApp? cond | bare
  unless (condArgs[0]?.bind identName?) == some var do return ← bare
  let some kindLit := condArgs[1]? | bare
  let some kind := kindLit.isStrLit? | bare
  -- `let err := caught` inside the branch names the exception in Python's `except … as err`.
  let body := doSeqItems th
  let (asName, body) := match body[0]? with
    | some b =>
        match (⟨b⟩ : TSyntax `doElem) with
        | `(doElem| let $n:ident := $v) | `(doElem| let mut $n:ident := $v) =>
            if identName? v == some var then (Json.str n.getId.toString, body.extract 1 body.size)
            else (Json.null, body)
        | _ => (Json.null, body)
    | none => (Json.null, body)
  let here := node "ExceptHandler"
    [("type", nameNode kind), ("name", asName), ("body", .arr (← liftStmts body.toList))]
  match el with
  | some e => return #[here] ++ (← liftHandlers var e)
  | none => return #[here]

/-- A `let`/`let mut` binding. Returns `true` when the following statement was folded in. -/
private partial def liftLet (name : String) (ty : Option Syntax) (v : Syntax)
    (next : Option Syntax) : Except String (Array Json × Bool) := do
  -- `let mut p := p` threads a mutated parameter and `… := default` hoists a branch-local; both are
  -- generated bindings with no Python statement behind them.
  if identName? v == some name then return (#[], false)
  if identName? v == some "default" || identName? v == some "emptyPyAny" then return (#[], false)
  let target := withTy (nameNode name) (ty <|> ascribedType? v)
  if let some r := pairedValueRest? target v next then
    return (#[← r], true)
  return (#[assignNode target (← liftTerm v)], false)

/-- Lift one `doElem`. The `Bool` says whether `next` was folded into the result.

Dispatch is on the node kind rather than by quotation: `doElem` has a lot of shapes, and one match
over a dozen quotation patterns is far more than Lean's elaborator wants to compile at once. -/
private partial def liftStmt (s : Syntax) (next : Option Syntax) :
    Except String (Array Json × Bool) := do
  let k := s.getKind
  if k == ``Lean.Parser.Term.doLet then
    let decl := s[3][0]
    if isKind decl ``Lean.Parser.Term.letPatDecl then
      return (#[assignNode (← liftTarget decl[0]) (← liftTerm decl[4])], false)
    unless isKind decl ``Lean.Parser.Term.letIdDecl do
      throw s!"lift: unsupported `let` binding ({decl.getKind})"
    let value := decl[4]
    let ty := if decl[2].getNumArgs == 0 then none else some decl[2][0][1]
    match identName? decl[0][0] with
    | some name => return ← liftLet name ty value next
    | none =>
      -- `let _ := ()` is the generated placeholder for an empty block.
      if tupleElems? value == some #[] then return (#[node "Pass" []], false)
      return (#[assignNode (← liftTarget decl[0][0]) (← liftTerm value)], false)
  if k == ``Lean.Parser.Term.doLetArrow then
    let decl := s[3]
    if isKind decl ``Lean.Parser.Term.doIdDecl then
      return (#[assignNode (nameNode decl[0].getId.toString) (← liftTerm decl[3])], false)
    unless isKind decl ``Lean.Parser.Term.doPatDecl do
      throw s!"lift: unsupported monadic `let` ({decl.getKind})"
    -- `let _ ← print …`: an effectful statement whose value is discarded.
    unless isKind decl[0] ``Lean.Parser.Term.hole do
      throw "lift: pattern binding in a monadic `let` is not supported"
    if let some inner := nestedBlock? decl[3] then
      return (← spliceBlock (← liftDoSeq inner), false)
    return (#[exprStmt (← liftTerm decl[3])], false)
  if k == ``Lean.Parser.Term.doReassign then
    let decl := s[0]
    if isKind decl ``Lean.Parser.Term.letPatDecl then
      return (#[assignNode (← liftTarget decl[0]) (← liftTerm decl[4])], false)
    let value := decl[4]
    match identName? decl[0][0] with
    | some lhs =>
      if let some r := setItemRebind? lhs value then return (#[← r], false)
      if let some r := delItemRebind? lhs value then return (#[← r], false)
      if let some r := mutatorRebind? lhs value then return (#[← r], false)
      return (#[assignNode (nameNode lhs) (← liftTerm value)], false)
    | none => return (#[assignNode (← liftTarget decl[0][0]) (← liftTerm value)], false)
  if k == ``Lean.Parser.Term.doFor then
    let some decl := s[1].getArgs[0]? | throw "lift: a `for` with no binder"
    return (#[node "For" [("target", ← liftTarget decl[1]), ("iter", ← liftTerm decl[3]),
      ("body", .arr (← liftDoSeq s[5])), ("orelse", .arr #[])]], false)
  if k == ``Lean.Parser.Term.doWhile then
    return (#[node "While" [("test", ← liftTerm s[1][1]), ("body", .arr (← liftDoSeq s[5])),
      ("orelse", .arr #[])]], false)
  if let some (cond, th, el) := doIfParts? s then
    let orelse ← match el with | some e => liftDoSeq e | none => pure #[]
    return (#[node "If" [("test", ← liftTerm cond), ("body", .arr (← liftDoSeq th)),
      ("orelse", .arr orelse)]], false)
  if k == ``Lean.Parser.Term.doReturn then
    let value ← if s[1].getNumArgs == 0 then pure Json.null else liftTerm s[1][0]
    return (#[node "Return" [("value", value)]], false)
  if k == ``Lean.Parser.Term.doBreak then return (#[node "Break" []], false)
  if k == ``Lean.Parser.Term.doContinue then return (#[node "Continue" []], false)
  if k == ``Lean.Parser.Term.doHave then return (#[← assertOfHave s[2]], false)
  if k == ``Lean.Parser.Term.doNested then return (← spliceBlock (← liftDoSeq s[1]), false)
  if k == ``Lean.Parser.Term.doTry then
    let mut handlers : Array Json := #[]
    let mut finalbody : Array Json := #[]
    -- `cl`, not `c`: Mathlib's cycle notation `c[...]` captures `c[4]`.
    for cl in s[2].getArgs do
      unless isKind cl ``Lean.Parser.Term.doCatch do
        throw s!"lift: unsupported `try` clause ({cl.getKind})"
      let some var := identName? cl[1] | throw "lift: `catch` binder is not a name"
      handlers := handlers ++ (← liftHandlers var cl[4])
    for f in s[3].getArgs do
      finalbody := finalbody ++ (← liftDoSeq f[1])
    return (#[node "Try"
      [("body", .arr (← liftDoSeq s[1])), ("handlers", .arr handlers),
       ("orelse", .arr #[]), ("finalbody", .arr finalbody)]], false)
  if k == ``Lean.Parser.Term.doExpr then
    -- `pure ()` closes a generated `do` block and has no Python counterpart.
    if let some ("pure", _) := runtimeApp? s[0] then return (#[], false)
    if let some r := raiseOf? s[0] then return (#[← r], false)
    if let some inner := nestedBlock? s[0] then
      return (← spliceBlock (← liftDoSeq inner), false)
    return (#[exprStmt (← liftTerm s[0])], false)
  throw s!"lift: unsupported statement ({k})"

end

/-! ## Undoing the mutation threading

A function that mutates a parameter returns it alongside its real value, through a generated
temporary: `p'_ret_1 = (hit + miss, counts); return p'_ret_1`. Both halves are put back. -/

/-- The right spine of `(a, (b, c))`, which is how codegen nests a threaded return tuple. -/
private partial def rightSpine (v : Json) : Array Json :=
  match jsonNodeType? v, (v.getObjValAs? (Array Json) "elts").toOption with
  | some "Tuple", some elts =>
      match elts[0]?, elts[1]? with
      | some a, some b => if elts.size == 2 then #[a] ++ rightSpine b else elts
      | _, _ => elts
  | _, _ => #[v]

/-- Drop the mutated parameters a `return` carries back; `none` when it carries none. -/
private def stripThreaded (threaded : Array String) (v : Json) : Option Json :=
  let isThreaded (e : Json) :=
    jsonNodeType? e == some "Name" &&
      match (e.getObjValAs? String "id").toOption with
      | some id => threaded.contains id
      | none => false
  let spine := rightSpine v
  let kept := Array.popWhile isThreaded spine
  if kept.size == spine.size then none
  else if kept.isEmpty then some .null
  else if kept.size == 1 then some kept[0]!
  else some (node "Tuple" [("elts", .arr kept)])

/-- Rewrite `p'_ret_N = e; return p'_ret_N` to `return e`, then drop the threaded parameters from
every `return`. Descends into the bodies of compound statements. -/
private partial def unthread (threaded : Array String) (stmts : Array Json) : Array Json := Id.run do
  let stmts := stmts.map fun s =>
    let recurse (field : String) (s : Json) : Json :=
      match (s.getObjValAs? (Array Json) field).toOption with
      | some body => s.setObjVal! field (.arr (unthread threaded body))
      | none => s
    recurse "finalbody" (recurse "handlers" (recurse "orelse" (recurse "body" s)))
  let mut out : Array Json := #[]
  let mut i := 0
  while i < stmts.size do
    let s := stmts[i]!
    let fused : Option Json := do
      guard (jsonNodeType? s == some "Assign")
      let name ← (s.getObjVal? "target").toOption.bind (·.getObjValAs? String "id" |>.toOption)
      guard (name.startsWith "p'_ret_")
      let nxt ← stmts[i + 1]?
      guard (jsonNodeType? nxt == some "Return")
      guard ((nxt.getObjVal? "value").toOption.bind (·.getObjValAs? String "id" |>.toOption)
        == some name)
      return node "Return" [("value", ← (s.getObjVal? "value").toOption)]
    let s := fused.getD s
    if fused.isSome then i := i + 1
    let s :=
      if jsonNodeType? s == some "Return" then
        match (s.getObjVal? "value").toOption.bind (stripThreaded threaded) with
        | some v => s.setObjVal! "value" v
        | none => s
      else s
    out := out.push s
    i := i + 1
  out

/-- The `doSeq` of a function body, through the `show`/`Id.run`/ascription wrappers. -/
private partial def funDoSeq? (t : Syntax) : Option Syntax :=
  if isKind t ``Lean.Parser.Term.do then some t[1]
  else if isKind t ``Lean.Parser.Term.show && isKind t[2] ``Lean.Parser.Term.fromTerm then
    funDoSeq? t[2][1]
  else if isKind t ``Lean.Parser.Term.paren || isKind t ``Lean.Parser.Term.typeAscription then
    funDoSeq? t[1]
  else match runtimeApp? t with
    | some ("run", args) => args[0]?.bind funDoSeq?
    | _ => none

/-- The parameters a function threads, which codegen opens with `let mut p := p`. -/
private def threadedParams (body : Syntax) : Array String := Id.run do
  let mut names : Array String := #[]
  for s in doSeqItems body do
    unless isKind s ``Lean.Parser.Term.doLet && s[1].getNumArgs > 0 do continue
    let decl := s[3][0]
    unless isKind decl ``Lean.Parser.Term.letIdDecl do continue
    match identName? decl[0][0], identName? decl[4] with
    | some n, some v => if n == v then names := names.push n
    | _, _ => pure ()
  return names

/-- A function body: `(show T from Id.run do …)` and friends, down to a statement list. -/
private partial def liftFunBody (t : Syntax) : Except String (Array Json) := do
  if isKind t ``Lean.Parser.Term.do then return ← liftDoSeq t[1]
  if isKind t ``Lean.Parser.Term.show && isKind t[2] ``Lean.Parser.Term.fromTerm then
    return ← liftFunBody t[2][1]
  if isKind t ``Lean.Parser.Term.let then
    let decl := t[2][0]
    if isKind decl ``Lean.Parser.Term.letIdDecl && decl[0][0].isIdent then
      let name := decl[0][0].getId.toString
      let ty := if decl[2].getArgs.isEmpty then none else some decl[2][0][1]
      let value := decl[4]
      let head := assignNode (withTy (nameNode name) (ty <|> ascribedType? value)) (← liftTerm value)
      return #[head] ++ (← liftFunBody t[4])
    throw "lift: pattern `let` in a function body is not supported"
  if isKind t ``Lean.Parser.Term.have then
    return #[← assertOfHave t[2]] ++ (← liftFunBody t[4])
  if isKind t ``Lean.Parser.Term.paren then return ← liftFunBody t[1]
  if let some inner := ascribedType? t then
    -- `((do …) : PyProofM _)`: the ascription names the effect, not a value.
    let _ := inner
    return ← liftFunBody t[1]
  if let some ("run", args) := runtimeApp? t then
    let some inner := args[0]? | throw "lift: `Id.run` applied to no argument"
    return ← liftFunBody inner
  return #[node "Return" [("value", ← liftTerm t)]]

/-- Does this body shape mean "a Python function" rather than "a module-level assignment"? A bare
expression is read as an assignment; only block structure forces a `def`. -/
private partial def bodyIsFunction (t : Syntax) : Bool :=
  if isKind t ``Lean.Parser.Term.do || isKind t ``Lean.Parser.Term.let
      || isKind t ``Lean.Parser.Term.have then true
  else if isKind t ``Lean.Parser.Term.show then
    isKind t[2] ``Lean.Parser.Term.fromTerm && bodyIsFunction t[2][1]
  else if isKind t ``Lean.Parser.Term.paren then bodyIsFunction t[1]
  else if isKind t ``Lean.Parser.Term.typeAscription then bodyIsFunction t[1]
  else match runtimeApp? t with
    | some ("run", args) => match args[0]? with
        | some inner => bodyIsFunction inner
        | none => false
    | _ => false

/-! ## Declarations -/

/-- A declaration name that carries no Python: the runnable twin, the proof obligations, and the
`IO Unit` wrapper whose whole body is a call to `main'`. -/
private def skipDecl (name : String) : Bool :=
  name == "main" || name.endsWith "'rn" || name.endsWith "_spec" || name.endsWith "_correct"

/-- The declared return type, when it says something about Python. `IO Unit` and `PyProofM _` name
the effect, not an annotation. -/
private def returnAnnotation? (sig : Syntax) : Option Json := do
  guard (!sig[1].getArgs.isEmpty)
  let ty := sig[1][0][1]
  match runtimeApp? ty with
  | some ("PyProofM", _) | some ("IO", _) => none
  | _ => liftType ty

/-- Lift one top-level command. `none` means "no Python lives here". -/
private def liftCommand (stx : Syntax) : Except String (Option Json) := do
  -- `open`, `namespace`, `end`, `set_option`, `attribute [simp, taste_ingr] f`, …
  unless isKind stx ``Lean.Parser.Command.declaration do return none
  let d := stx[1]
  -- `theorem`, `example`, `instance`, `structure`: proof or runtime scaffolding, never Python.
  unless isKind d ``Lean.Parser.Command.definition do return none
  unless isKind d[3] ``Lean.Parser.Command.declValSimple do
    throw "lift: a `def` with no `:=` body"
  let name := d[1][0].getId.toString
  if skipDecl name then return none
  let sig := d[2]
  -- A default argument (`def f(a, b=10)`) becomes an `optParam` binder, so these come before `:=`.
  let mut binderParams : Array (String × Option Syntax) := #[]
  let mut defaults : Array Json := #[]
  for b in sig[0].getArgs do
    -- Implicit and instance binders are Lean's generality, never a Python parameter.
    if isKind b ``Lean.Parser.Term.implicitBinder || isKind b ``Lean.Parser.Term.instBinder then
      continue
    unless isKind b ``Lean.Parser.Term.explicitBinder do
      throw s!"lift: `{name}` takes a non-explicit Lean binder ({b.getKind})"
    let ty := if b[2].getNumArgs == 0 then none else some b[2][1]
    for id in b[1].getArgs do
      let some n := identName? id | throw s!"lift: `{name}` has a binder that is not a name"
      binderParams := binderParams.push (n, ty)
    unless b[3].getNumArgs == 0 do
      unless isKind b[3][0] ``Lean.Parser.Term.binderDefault do
        throw s!"lift: `{name}` has a binder with a tactic default"
      defaults := defaults.push (← liftTerm b[3][0][1])
  let (params, body) ← peelFun d[3][1] binderParams
  if params.isEmpty && !bodyIsFunction body then
    return some (assignNode (nameNode name) (← liftTerm body))
  let threaded := ((funDoSeq? body).map threadedParams).getD #[]
  let stmts := unthread threaded (← liftFunBody body)
  return some (node "FunctionDef"
    [("name", .str name), ("args", argumentsNode params defaults),
     ("body", .arr (if stmts.isEmpty then #[node "Pass" []] else stmts)),
     ("decorator_list", .arr #[]), ("returns", (returnAnnotation? sig).getD .null),
     ("type_comment", .null), ("type_params", .arr #[])])

/-- `if __name__ == "__main__": main'()`, which codegen turns into the `main` wrapper. -/
private def mainGuard : Json :=
  node "If"
    [("test", compareNode "eq" (nameNode "__name__") (constNode (.str "__main__"))),
     ("body", .arr #[exprStmt (callNode (nameNode "main'") #[])]),
     ("orelse", .arr #[]), ("is_main_guard", .bool true)]

/-! ## Entry point -/

/-- Lift PastaLean-generated Lean source into the JSON IR. -/
def liftModule (src : String) : CoreM (Except String Json) := do
  let inputCtx := Parser.mkInputContext src "<lift>"
  let (_, headerState, headerMsgs) ← Parser.parseHeader inputCtx
  if headerMsgs.hasErrors then
    return .error "lift: the file's `import` header does not parse"
  let pmctx : Parser.ParserModuleContext := { env := ← getEnv, options := ← getOptions }
  let mut state := headerState
  let mut log := headerMsgs
  let mut body : Array Json := #[]
  let mut sawMain := false
  repeat
    let (stx, state', log') := Parser.parseCommand inputCtx pmctx state log
    state := state'
    if log'.hasErrors then
      let errs := log'.toList.filter (·.severity == .error)
      let msgs ← errs.mapM fun m => do
        return s!"{m.pos.line}:{m.pos.column}: {← m.data.toString}"
      return .error s!"lift: the source does not parse as Lean\n{String.intercalate "\n" msgs}"
    log := log'
    if stx.isOfKind ``Parser.Command.eoi then break
    let line := (inputCtx.fileMap.toPosition (stx.getPos?.getD 0)).line
    match liftCommand stx with
    | .error e => return .error s!"line {line}: {e}"
    | .ok none => pure ()
    | .ok (some j) =>
        if (j.getObjValAs? String "name").toOption == some "main'" then sawMain := true
        body := body.push j
  if sawMain then body := body.push mainGuard
  return .ok (node "Module" [("body", .arr body)])

end PastaLean.PyIR
