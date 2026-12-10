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
-- `d.get(k)` is `Optional[V]` (runtime `pyGetOpt?`, which does not nest an `Optional` value); `d.get(k, default)` is `V`.
#guard typeOfExpr {} (envOf [("d", .dict .str .int)]) (call (attr (name "d") "get") [const (.str "k")]) == PyType.opt .int
#guard typeOfExpr {} (envOf [("d", .dict .str .int)]) (call (attr (name "d") "get") [const (.str "k"), const (.num 0)]) == PyType.int
#guard typeOfExpr {} (envOf [("d", .dict .str .int)]) (call (attr (name "d") "items") []) == .list (.tuple [.str, .int])
-- A stored `None` reads the same as an absent key, so `get` on an `Optional`- or `Any`-valued dict does not nest.
#guard typeOfExpr {} (envOf [("d", .dict .str (.opt .str))]) (call (attr (name "d") "get") [const (.str "k")]) == PyType.opt .str
#guard typeOfExpr {} (envOf [("d", .dict .str .any)]) (call (attr (name "d") "get") [const (.str "k")]) == PyType.any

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

/-! ### Annotations — an `Any` dict value is the dynamic top, as an `Any` list element is -/

private def tupleOf (elts : List Json) : Json :=
  Json.mkObj [("node_type", .str "Tuple"), ("elts", Json.arr elts.toArray)]
private def dictAnn (k v : Json) : Json := subscript (name "Dict") (tupleOf [k, v])

#guard ofAnnotation (dictAnn (name "str") (name "Any")) == PyType.dict .str .any
#guard ofAnnotation (subscript (name "List") (dictAnn (name "str") (name "Any"))) == PyType.list (.dict .str .any)
#guard ofAnnotation (dictAnn (name "str") (name "int")) == PyType.dict .str .int
#guard (PyType.dict .str .any).boxesAny == true
#guard (PyType.opt (.dict .str .any)).boxesAny == true
#guard (PyType.dict .str .int).boxesAny == false
-- Only a value written `Any` becomes the dynamic top; a value type the reader does not know stays unknown.
#guard ofAnnotation (dictAnn (name "str") (subscript (name "Deque") (name "int"))) == PyType.dict .str .unknown
-- An `Optional[Any]` is just `Any`, and a dict key is never boxed.
#guard (PyType.opt .any).boxesAny == false
#guard (PyType.dict .any .int).boxesAny == false
-- A nullable local with a dynamic container inside is ascribed; a nullable `Any` is not.
#guard (PyType.opt (.dict .str .any)).needsAscription == true
#guard (PyType.opt .any).needsAscription == false
#guard (PyType.opt (.dict .str .int)).needsAscription == true

/-! ### Box markers — a subscript or `get` over a container of dynamic values -/

private def sliceFlag (stamped : Json) (field : String) : Bool :=
  ((getField stamped "slice").bind (getField · field)) == some (Json.bool true)

private def boxEnv : Env := envOf [("p", .dict .str .any), ("m", .dict .str (.dict .str .int))]

-- The first level into a `dict[str, Any]` keeps its key and boxes the stored value.
#guard sliceFlag (markBoxIndex {} boxEnv (subscript (name "p") (const (.str "a")))) "_box_value"
#guard !sliceFlag (markBoxIndex {} boxEnv (subscript (name "p") (const (.str "a")))) "_box_index"
-- The next level reads a boxed `PyAny`, so its index boxes too.
#guard sliceFlag (markBoxIndex {} boxEnv (subscript (subscript (name "p") (const (.str "a"))) (const (.str "b")))) "_box_index"
-- A typed container of concrete values boxes nothing.
#guard !sliceFlag (markBoxIndex {} boxEnv (subscript (subscript (name "m") (const (.str "a"))) (const (.str "b")))) "_box_index"
#guard !sliceFlag (markBoxIndex {} boxEnv (subscript (name "m") (const (.str "a")))) "_box_value"
-- A two-argument `get` on a `dict[str, Any]` boxes its default; one on a concrete dict does not.
#guard ((markBoxDefault {} boxEnv (call (attr (name "p") "get") [const (.str "k"), const .null])).getObjValAs? Bool "_box_default").toOption == some true
#guard ((markBoxDefault {} boxEnv (call (attr (name "m") "get") [const (.str "k"), const .null])).getObjValAs? Bool "_box_default").toOption != some true

/-! ### A bare `dict` element of a list or set parameter is `dict[Any, Any]` -/

private def listOfBare : Json := subscript (name "List") (name "dict")

-- The annotation itself still reads as unknown; only a parameter lifts it.
#guard ofAnnotation listOfBare == PyType.list (.dict .unknown .unknown)
#guard liftBareDicts (ofAnnotation listOfBare) == PyType.list (.dict .any .any)
#guard liftBareDicts (PyType.set (.dict .unknown .unknown)) == PyType.set (.dict .any .any)
#guard liftBareDicts (PyType.list (.list (.dict .unknown .unknown))) == PyType.list (.list (.dict .any .any))
-- An `Optional` parameter, a bare `dict` parameter and a typed dict element keep their reading.
#guard liftBareDicts (PyType.opt (.list (.dict .unknown .unknown))) == PyType.opt (.list (.dict .unknown .unknown))
#guard liftBareDicts (ofAnnotation (name "dict")) == PyType.dict .unknown .unknown
#guard liftBareDicts (PyType.list (.dict .str .int)) == PyType.list (.dict .str .int)
#guard liftBareDicts (PyType.dict .str (.dict .unknown .unknown)) == PyType.dict .str (.dict .unknown .unknown)
-- A dict with an `Any` key is read as written by a return or a local.
#guard (PyType.dict .any .any).boxesAny == false

private def bareEnv : Env := envOf [("e", .dict .any .any), ("k", .str)]
private def compareOf (op : String) (left right : Json) : Json :=
  Json.mkObj [("node_type", .str "Compare"), ("op", .str op), ("left", left), ("right", right)]

-- The key of such a dict is boxed on every read, store and membership test.
#guard sliceFlag (markBoxIndex {} bareEnv (subscript (name "e") (name "k"))) "_box_index"
#guard ((markBoxNeedle {} bareEnv (compareOf "in" (name "k") (name "e"))).getObjValAs? Bool "_box_needle").toOption == some true
#guard ((markBoxNeedle {} bareEnv (compareOf "notin" (name "k") (name "e"))).getObjValAs? Bool "_box_needle").toOption == some true
#guard ((markBoxNeedle {} boxEnv (compareOf "in" (name "k") (name "m"))).getObjValAs? Bool "_box_needle").toOption != some true

/-! ### `_unbox` — a concrete annotation on a read of a boxed value -/

private def declAssign (target value ann : Json) : Json :=
  Json.mkObj [("node_type", .str "Assign"), ("target", target), ("value", value), ("_decl_ty", ann)]
private def unboxFlag (stmt : Json) : Bool :=
  ((getField stmt "value").bind (getField · "_unbox")) == some (Json.bool true)
private def optionalStr : Json :=
  Json.mkObj [("node_type", .str "BinOp"), ("op", .str "bitor"), ("left", name "str"), ("right", const .null)]

#guard unboxFlag (markUnbox {} boxEnv (declAssign (name "tags") (subscript (name "p") (const (.str "tags"))) (subscript (name "List") (name "str"))))
#guard unboxFlag (markUnbox {} boxEnv (declAssign (name "inner") (subscript (name "p") (const (.str "a"))) (dictAnn (name "str") (name "Any"))))
#guard unboxFlag (markUnbox {} boxEnv (declAssign (name "v") (call (attr (name "p") "get") [const (.str "name")]) optionalStr))
-- A declared `Any`, or a read of a container of concrete values, is left alone.
#guard !unboxFlag (markUnbox {} boxEnv (declAssign (name "w") (subscript (name "p") (const (.str "a"))) (name "Any")))
#guard !unboxFlag (markUnbox {} boxEnv (declAssign (name "c") (subscript (name "m") (const (.str "a"))) (name "int")))
