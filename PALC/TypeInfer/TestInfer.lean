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

/-! ### Annotations: an `Any` dict value is the dynamic top for a dynamic reader -/

-- `tupleOf` is the one defined above, for `markTupleArgs`.
private def dictAnn (k v : Json) : Json := subscript (name "Dict") (tupleOf [k, v])

#guard ofAnnotation (dictAnn (name "str") (name "Any")) (anyDynamic := true) == PyType.dict .str .any
#guard ofAnnotation (subscript (name "List") (dictAnn (name "str") (name "Any"))) (anyDynamic := true) == PyType.list (.dict .str .any)
-- A reader without the flag keeps the gradual reading.
#guard ofAnnotation (dictAnn (name "str") (name "Any")) == PyType.dict .str .unknown
#guard ofAnnotation (dictAnn (name "str") (name "int")) == PyType.dict .str .int
#guard (PyType.dict .str .any).boxesAny == true
#guard (PyType.opt (.dict .str .any)).boxesAny == true
#guard (PyType.dict .str .int).boxesAny == false
-- Only a value written `Any` becomes the dynamic top; a value type the reader does not know stays unknown.
#guard ofAnnotation (dictAnn (name "str") (subscript (name "Deque") (name "int"))) == PyType.dict .str .unknown
-- An `Optional[Any]` is just `Any`, and a dict key is never boxed.
#guard (PyType.opt .any).boxesAny == false
#guard (PyType.dict .any .int).boxesAny == false
-- A nullable local is ascribed only when its payload is fully known; otherwise Lean infers it from the value.
#guard (PyType.opt (.dict .str .any)).needsAscription == false
#guard (PyType.opt .any).needsAscription == false
#guard (PyType.opt (.dict .str .int)).needsAscription == true

/-! ### Box markers: a subscript or `get` over a container of dynamic values -/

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
-- A value typed `Any` is a plain map or a boxed value that `pyGetD` does not take, so its default stays as written.
#guard ((markBoxDefault {} (envOf [("d", .any)]) (call (attr (name "d") "get") [const (.str "k"), const (.num 0)])).getObjValAs? Bool "_box_default").toOption != some true
-- A list the solver widened to `list[Any]` (a list of counters it could not type) boxes neither its index nor a value.
#guard !sliceFlag (markBoxIndex {} (envOf [("cc", .list .any)]) (subscript (subscript (name "cc") (const (.num 0))) (const (.num 0)))) "_box_index"
#guard !sliceFlag (markBoxIndex {} (envOf [("cc", .list .any)]) (subscript (name "cc") (const (.num 0)))) "_box_value"

/-! ### `_unbox`: a concrete annotation on a read of a boxed value -/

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

/-! ### A `dict[K, Any]` return is the codomain only when every return fits it -/

private def dictDisplay (entries : List (String × Json)) : Json :=
  Json.mkObj [("node_type", .str "Dict"), ("entries", Json.arr (entries.map fun (k, v) =>
    Json.mkObj [("key", const (.str k)), ("value", v)]).toArray)]
private def annotatedFn (fname : String) (retAnn : Json) (body : List Json) : Json :=
  Json.mkObj [("node_type", .str "FunctionDef"), ("name", .str fname),
    ("args", Json.mkObj [("args", Json.arr #[])]), ("returns", retAnn), ("body", Json.arr body.toArray)]
private def anyDictAnn : Json := dictAnn (name "str") (name "Any")
private def anyDictStamp (stamped : Json) : Option Bool :=
  (getField stamped "returns").bind fun r => (r.getObjValAs? Bool "_any_dict_return").toOption

-- Returns and locals are lowered against `Any`, list and tuple types with no other condition.
#guard (PyType.any).boxesAnyThroughListsAndTuples == true
#guard (PyType.list (.tuple [.str, .any])).boxesAnyThroughListsAndTuples == true
#guard (PyType.dict .str .any).boxesAnyThroughListsAndTuples == false
#guard (PyType.opt (.dict .str .any)).boxesAnyThroughListsAndTuples == false
-- Only a dict of `Any` values with a scalar key, or `Optional` of one, can be the codomain.
#guard anyDictReturn? (.dict .str .any) == some (.dict .str .any)
#guard anyDictReturn? (.opt (.dict .int .any)) == some (.dict .int .any)
#guard anyDictReturn? (.dict .str .int) == none
#guard anyDictReturn? (.dict .any .any) == none
-- A display of mixed values or holding a `None` fits; one of `int` values, or a local of that type, keeps its own type.
#guard returnTypeFromEnv {} (envOf []) (annotatedFn "f" anyDictAnn
  [ret (dictDisplay [("a", const (.num 1)), ("b", const (.str "x"))])]) == PyType.dict .str .any
#guard returnTypeFromEnv {} (envOf []) (annotatedFn "f" anyDictAnn
  [ret (dictDisplay [("a", const (.num 1)), ("b", const .null)])]) == PyType.dict .str .any
#guard returnTypeFromEnv {} (envOf []) (annotatedFn "f" anyDictAnn
  [ret (dictDisplay [("a", const (.num 1)), ("b", const (.num 2))])]) == PyType.dict .str .int
#guard returnTypeFromEnv {} (envOf [("d", .dict .str .int)]) (annotatedFn "f" anyDictAnn [ret (name "d")])
  == PyType.dict .str .int
-- Elsewhere in a return annotation a dict of `Any` values is typed by the body; `List[Any]` keeps its signature.
#guard returnTypeFromEnv {} (envOf []) (annotatedFn "f" (subscript (name "List") anyDictAnn)
  [ret (listOf [dictDisplay [("a", const (.num 1))]])]) == PyType.list (.dict .str .int)
#guard returnTypeFromEnv {} (envOf []) (annotatedFn "f" (subscript (name "Tuple") (tupleOf [anyDictAnn, name "int"]))
  [ret (tupleOf [dictDisplay [("a", const (.num 1))], const (.num 2)])]) == PyType.tuple [.dict .str .int, .int]
#guard returnTypeFromEnv {} (envOf []) (annotatedFn "f" (dictAnn (name "Any") (name "Any"))
  [ret (dictDisplay [("a", const (.num 1))])]) == PyType.dict .str .int
#guard returnTypeFromEnv {} (envOf []) (annotatedFn "f" (subscript (name "List") (name "Any"))
  [ret (listOf [const (.num 1)])]) == PyType.list .any
-- The mark codegen reads is `true` only when the signature is the declared type.
#guard anyDictStamp (markAnyDictReturn (.dict .str .any) (annotatedFn "f" anyDictAnn [])) == some true
#guard anyDictStamp (markAnyDictReturn (.dict .str .int) (annotatedFn "f" anyDictAnn [])) == some false
#guard anyDictStamp (markAnyDictReturn (.dict .str .int) (annotatedFn "f" (dictAnn (name "str") (name "int")) [])) == none

/-! ### A parameter holding a dict of `Any` values is typed only when every use reads it element by element -/

private def forLoop (target iter : Json) (body : List Json) : Json :=
  Json.mkObj [("node_type", .str "For"), ("target", target), ("iter", iter), ("body", Json.arr body.toArray)]
private def compareNode (op : String) (left right : Json) : Json :=
  Json.mkObj [("node_type", .str "Compare"), ("op", .str op), ("left", left), ("right", right)]
private def funcDefAnn (fname : String) (params : List (String × Json)) (body : List Json) : Json :=
  let args := params.toArray.map fun (p, a) => Json.mkObj [("arg", .str p), ("annotation", a)]
  Json.mkObj [("node_type", .str "FunctionDef"), ("name", .str fname),
    ("args", Json.mkObj [("args", Json.arr args)]), ("body", Json.arr body.toArray)]
private def listOfAnyDicts : Json := subscript (name "List") anyDictAnn

#guard usesLeaveTypeOpen "xs" (Json.arr #[forLoop (name "e") (name "xs") [exprS (subscript (name "e") (const (.str "a")))]])
#guard usesLeaveTypeOpen "xs" (Json.arr #[ret (call (name "len") [name "xs"])])
#guard usesLeaveTypeOpen "xs" (Json.arr #[ret (compareNode "in" (const (.str "k")) (name "xs"))])
#guard usesLeaveTypeOpen "xs" (Json.arr #[ret (subscript (subscript (name "xs") (const (.num 0))) (const (.str "a")))])
#guard usesLeaveTypeOpen "r" (Json.arr #[ret (compareNode "isnot" (name "r") (const .null))])
-- Passed on, returned whole, or a method called on it: the parameter keeps the type Lean infers from that use.
#guard !usesLeaveTypeOpen "xs" (Json.arr #[ret (call (name "inner") [name "xs"])])
#guard !usesLeaveTypeOpen "xs" (Json.arr #[ret (name "xs")])
#guard !usesLeaveTypeOpen "xs" (Json.arr #[exprS (call (attr (name "xs") "append") [const (.num 1)])])
-- Only a dict of `Any` values below the top of the type counts; a `Dict[str, Any]` parameter has its own stamp.
#guard nestsAnyDict (.list (.dict .str .any)) == true
#guard nestsAnyDict (.opt (.dict .str .any)) == true
#guard nestsAnyDict (.dict .str (.dict .str .any)) == true
#guard nestsAnyDict (.dict .str .any) == false
#guard nestsAnyDict (.list (.dict .any .any)) == false
#guard nestsAnyDict (.list (.dict .str .int)) == false
-- The solver reads such a parameter the way codegen emits it.
#guard (paramSeed (funcDefAnn "f" [("xs", listOfAnyDicts)] [ret (call (name "len") [name "xs"])])).get? "xs"
  == some (.list (.dict .str .any))
#guard (paramSeed (funcDefAnn "f" [("xs", listOfAnyDicts)] [ret (call (name "inner") [name "xs"])])).get? "xs"
  == some (.list (.dict .str .unknown))
-- A parameter the function changes in place is handed back to its caller whole, so it reads as the plain annotation.
private def threadedOn (params : List String) (fn : Json) : Json :=
  fn.setObjVal! "_threaded_params" (Json.arr (params.map Json.str).toArray)
#guard (paramSeed (threadedOn ["xs"] (funcDefAnn "f" [("xs", listOfAnyDicts)] [ret (call (name "len") [name "xs"])]))).get? "xs"
  == some (.list (.dict .str .unknown))
