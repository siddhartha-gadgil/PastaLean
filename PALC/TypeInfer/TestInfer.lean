import TypeInfer

/-! Unit checks for the typing rules and the fixpoint. Each `#guard` fails the build if false. -/

open Lean TypeInfer
open TypeInfer.PyType (join)

/-! ### IR builders (matching what `node_visitor.py` emits) -/

private def name (id : String) : Json := Json.mkObj [("node_type", .str "Name"), ("id", .str id)]
private def const (v : Json) (kind : String := "") : Json :=
  let base := [("node_type", Json.str "Constant"), ("value", v)]
  Json.mkObj (if kind.isEmpty then base else base ++ [("python_literal_kind", .str kind)])
private def listOf (elts : List Json) : Json :=
  Json.mkObj [("node_type", .str "List"), ("elts", Json.arr elts.toArray)]
private def binop (op : String) (l r : Json) : Json :=
  Json.mkObj [("node_type", .str "BinOp"), ("op", .str op), ("left", l), ("right", r)]
private def call (fn : Json) (args : List Json) : Json :=
  Json.mkObj [("node_type", .str "Call"), ("func", fn), ("args", Json.arr args.toArray), ("keywords", Json.arr #[])]
private def attr (recv : Json) (a : String) : Json :=
  Json.mkObj [("node_type", .str "Attribute"), ("value", recv), ("attr", .str a)]
private def subscript (c i : Json) : Json :=
  Json.mkObj [("node_type", .str "Subscript"), ("value", c), ("slice", i)]

private def envOf (kvs : List (String × PyType)) : Env :=
  kvs.foldl (fun m (k, v) => m.insert k v) (Std.HashMap.emptyWithCapacity)

/-! ### `typeOfExpr` — expression typing under an environment -/

-- Name lookup (the case whose double-read bug made every lookup fail).
#guard typeOfExpr {} (envOf [("x", .int)]) (name "x") == PyType.int
#guard typeOfExpr {} (envOf []) (name "x") == PyType.unknown

-- Arithmetic promotes; `int + int` stays int (not ℚ), `int + float` is float.
#guard typeOfExpr {} (envOf [("x", .int)]) (binop "add" (name "x") (const (.num 1))) == PyType.int
#guard typeOfExpr {} (envOf [("x", .float)]) (binop "add" (name "x") (const (.num 1))) == PyType.float
-- Python `/` is true division: `int / int` is a `float`, never an `int`.
#guard typeOfExpr {} (envOf [("x", .int)]) (binop "div" (name "x") (const (.num 2))) == PyType.float
#guard typeOfExpr {} (envOf [("x", .int)]) (binop "floordiv" (name "x") (const (.num 2))) == PyType.int
-- `[0] * n` is a list, not arithmetic.
#guard typeOfExpr {} (envOf [("n", .int)]) (binop "mul" (listOf [const (.num 0)]) (name "n")) == .list .int
#guard typeOfExpr {} (envOf [("n", .int)]) (binop "mul" (const (.num 2)) (name "n")) == PyType.int

-- Subscript reads the element / value type.
#guard typeOfExpr {} (envOf [("xs", .list .str)]) (subscript (name "xs") (const (.num 0))) == PyType.str
#guard typeOfExpr {} (envOf [("d", .dict .str .int)]) (subscript (name "d") (const (.str "k"))) == PyType.int

-- Builtins and methods.
#guard typeOfExpr {} (envOf [("xs", .list .int)]) (call (name "len") [name "xs"]) == PyType.int
#guard typeOfExpr {} (envOf []) (call (name "range") [const (.num 5)]) == .list .int
#guard typeOfExpr {} (envOf [("s", .str)]) (call (attr (name "s") "split") [const (.str ",")]) == .list .str
-- `d.get(k)` is `Optional[V]` (runtime `pyGetOpt?`); `d.get(k, default)` is `V`.
#guard typeOfExpr {} (envOf [("d", .dict .str .int)]) (call (attr (name "d") "get") [const (.str "k")]) == PyType.opt .int
#guard typeOfExpr {} (envOf [("d", .dict .str .int)]) (call (attr (name "d") "get") [const (.str "k"), const (.num 0)]) == PyType.int
#guard typeOfExpr {} (envOf [("d", .dict .str .int)]) (call (attr (name "d") "items") []) == .list (.tuple [.str, .int])

/-! ### `applyStmt` — how a statement updates the environment -/

private def assign (target value : Json) : Json :=
  Json.mkObj [("node_type", .str "Assign"), ("target", target), ("value", value)]
private def exprStmt (value : Json) : Json :=
  Json.mkObj [("node_type", .str "Expr"), ("value", value)]

-- `xs = []` then `xs.append(3)` teaches `xs : list[int]` even though the literal was empty.
#guard
  let e0 := applyStmt {} (envOf []) (assign (name "xs") (listOf []))
  let e1 := applyStmt {} e0 (exprStmt (call (attr (name "xs") "append") [const (.num 3)]))
  e1.get? "xs" == some (.list .int)

-- `d = {}` then `d["k"] = 5` teaches `d : dict[str, int]`.
#guard
  let e0 := applyStmt {} (envOf []) (assign (name "d")
    (Json.mkObj [("node_type", .str "Dict"), ("entries", Json.arr #[])]))
  let e1 := applyStmt {} e0 (assign (subscript (name "d") (const (.str "k"))) (const (.num 5)))
  e1.get? "d" == some (.dict .str .int)

-- `for i in range(n)` binds `i : int`.
#guard
  (applyStmt {} (envOf []) (Json.mkObj
    [("node_type", .str "For"), ("target", name "i"), ("iter", call (name "range") [name "n"])])).get? "i"
  == some PyType.int

-- Conflicting assignments join to `any`, which is left unstamped (no wrong type ascribed).
#guard
  let e0 := applyStmt {} (envOf []) (assign (name "v") (const (.num 1)))
  let e1 := applyStmt {} e0 (assign (name "v") (const (.str "s")))
  e1.get? "v" == some PyType.any

-- A call resolves through `sigs`: if `helper` returns `str`, then `x = helper()` gives `x : str`.
#guard
  let sigs : Sigs := (Std.HashMap.emptyWithCapacity).insert "helper" .str
  typeOfExpr sigs (envOf []) (call (name "helper") []) == PyType.str
-- A builtin still wins over `sigs` (a user function named `len` can't hijack the builtin).
#guard
  let sigs : Sigs := (Std.HashMap.emptyWithCapacity).insert "len" .str
  typeOfExpr sigs (envOf [("xs", .list .int)]) (call (name "len") [name "xs"]) == PyType.int

/-! ### `collectSigs` — a function's return type, to a fixpoint -/

private def funcDef (fname : String) (body : List Json) : Json :=
  Json.mkObj [("node_type", .str "FunctionDef"), ("name", .str fname),
    ("args", Json.mkObj [("args", Json.arr #[])]), ("body", Json.arr body.toArray)]
private def ret (v : Json) : Json := Json.mkObj [("node_type", .str "Return"), ("value", v)]
private def module (fns : List Json) : Json :=
  Json.mkObj [("node_type", .str "Module"), ("body", Json.arr fns.toArray)]

-- `producer` returns a list[int]; `consumer` returns `producer()`, so it too is list[int]
-- (the type flows across the call, resolved by the module fixpoint).
#guard
  let producer := funcDef "producer" [ret (listOf [const (.num 1)])]
  let consumer := funcDef "consumer" [ret (call (name "producer") [])]
  let (sigs, _) := collectSigs (module [producer, consumer])
  sigs.get? "consumer" == some (.list .int)

/-! ### P2b — an argument's type flows to an unannotated parameter -/

private def funcDefP (fname : String) (params : List String) (body : List Json) : Json :=
  let args := params.toArray.map fun p => Json.mkObj [("arg", .str p), ("annotation", Json.null)]
  Json.mkObj [("node_type", .str "FunctionDef"), ("name", .str fname),
    ("args", Json.mkObj [("args", Json.arr args)]), ("body", Json.arr body.toArray)]
private def exprS (v : Json) : Json := Json.mkObj [("node_type", .str "Expr"), ("value", v)]

-- `caller` calls `sink(5)`; `sink`'s unannotated param `x` is refined to `int`.
#guard
  let sink := funcDefP "sink" ["x"] [ret (name "x")]
  let caller := funcDefP "caller" [] [exprS (call (name "sink") [const (.num 5)])]
  let (_, params) := collectSigs (module [sink, caller])
  (params.get? "sink").getD #[] == #[PyType.int]

-- Conflicting call sites (`sink(5)` and `sink("s")`) leave the param `any` — no wrong ascription.
#guard
  let sink := funcDefP "sink" ["x"] [ret (name "x")]
  let c1 := funcDefP "c1" [] [exprS (call (name "sink") [const (.num 5)])]
  let c2 := funcDefP "c2" [] [exprS (call (name "sink") [const (.str "s")])]
  let (_, params) := collectSigs (module [sink, c1, c2])
  (params.get? "sink").getD #[] == #[PyType.any]

/-! ### `listUsePorted`: a `del` from a list keeps it off `Array` backing -/

private def sliceOf (lo hi : Json) : Json :=
  Json.mkObj [("node_type", .str "Slice"), ("lower", lo), ("upper", hi), ("step", Json.null)]
private def delStmt (targets : List Json) : Json :=
  Json.mkObj [("node_type", .str "Delete"), ("targets", Json.arr targets.toArray)]

-- `del xs[i]` and `del xs[a:b]` rebuild `xs` through `List`-only runtime functions: not `Array`-portable.
#guard !listUsePorted "xs" true (delStmt [subscript (name "xs") (const (.num 0))])
#guard !listUsePorted "xs" true (delStmt [subscript (name "xs") (sliceOf (const (.num 1)) (const (.num 3)))])
#guard !listUsePorted "xs" true
  (delStmt [subscript (name "ys") (const (.num 0)), subscript (name "xs") (const (.num 1))])
-- Deleting from another list, or reading `xs[i]`, leaves `xs` portable.
#guard listUsePorted "xs" true (delStmt [subscript (name "ys") (const (.num 0))])
#guard listUsePorted "xs" true (subscript (name "xs") (const (.num 0)))

/-! ### `markTupleArgs`: which tuples a `tuple[T, ...]` parameter converts to a list -/

private def tupleOf (elts : List Json) : Json :=
  Json.mkObj [("node_type", .str "Tuple"), ("elts", Json.arr elts.toArray)]
-- The markers `stampModuleWith` writes for `def f(xs: Tuple[T, ...])`: position 0 holds `T`.
private def tupleParamSigs (t : PyType) : Sigs :=
  let sigs : Sigs := (Std.HashMap.emptyWithCapacity).insert "!tuple_param:f" .none
  sigs.insert "!tuple_param:f#0" t
-- Is `arg` in `f(arg)` marked for conversion to the list of its members?
private def convertsArg (t : PyType) (env : Env) (arg : Json) : Bool :=
  let marked := markTupleArgs (tupleParamSigs t) env (call (name "f") [arg])
  match (marked.getObjValAs? (Array Json) "args").toOption with
  | some #[a] => (a.getObjValAs? Bool "_tuple_to_list").toOption == some true
  | _ => false

-- Members of one known type that fits `T` are converted, also for `Tuple[Any, ...]`.
#guard convertsArg .int (envOf []) (tupleOf [const (.num 1), const (.num 2)])
#guard convertsArg .str (envOf [("p", .str)]) (tupleOf [const (.str "a"), name "p"])
#guard convertsArg .any (envOf []) (tupleOf [const (.str "a"), const (.str "b")])
-- `(1, (2, 3))` has the Lean type of `(1, 2, 3)`, so converting it would give three members where
-- Python has two. It is not converted, for `Tuple[Any, ...]` or for `Tuple[int, ...]`.
#guard !convertsArg .any (envOf []) (tupleOf [const (.num 1), tupleOf [const (.num 2), const (.num 3)]])
#guard !convertsArg .int (envOf []) (tupleOf [const (.num 1), tupleOf [const (.num 2), const (.num 3)]])
-- A member whose type is not known is not converted.
#guard !convertsArg .str (envOf []) (tupleOf [const (.str "a"), name "p"])
