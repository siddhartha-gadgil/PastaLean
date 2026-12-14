import TypeInfer.PyType

/-!
# Python annotations ↔ `PyType`

`ofAnnotation` reads a type annotation out of the JSON IR, `toAnnotation?` writes one back.
`node_visitor` normalises `typing.List[int]` to `list[int]` and `Optional[X]` to `X | None` before
the IR reaches here, so only the builtin generic spellings need handling.
-/

namespace TypeInfer

open Lean

private def nodeType? (json : Json) : Option String :=
  (json.getObjValAs? String "node_type").toOption

/-- `typing`'s capitalised spellings, folded onto the builtin ones. -/
private def canonical (name : String) : String :=
  match name with
  | "Int" => "int" | "Bool" => "bool" | "String" | "Str" => "str" | "Float" => "float"
  | "List" => "list" | "Set" => "set" | "FrozenSet" => "frozenset"
  | "Dict" | "Mapping" => "dict" | "Tuple" => "tuple" | "Sequence" | "Iterable" => "list"
  | n => n

/-- Builtin annotation names. Anything else is a user class. `Any`/`object` are the *gradual*
dynamic type — "no static information" — so they read as `.unknown` (⊥), NOT `.any` (⊤, which means
concrete types that genuinely conflict, e.g. an `int | str` union that must be boxed). -/
private def baseTypes : List (String × PyType) :=
  -- A BARE, unparameterised `list`/`set` annotation (`def f(xs: list)`) means `list[Any]` in Python;
  -- the element is the dynamic top (`.any`→`PyAny`), NOT `.unknown` (⊥) — ⊥ is right for an inferable
  -- *value* (an RHS literal can fill it) but a *parameter* has no RHS, so ⊥ leaves `List ?m` stuck.
  -- A boxed list is indexed/iterated by a concrete `Int`, which the `List PyAny` instances handle.
  -- NOTE `dict`/`tuple` stay `.unknown`: a boxed `PyDict PyAny PyAny` cannot be keyed by a
  -- concrete `Int` (`PyDictKeyPop`'s `outParam` key resolves to `PyAny`, and an `Int` key pins it to
  -- `ℤ` with no coercion) — a bare `dict` param needs key/value back-inference from usage instead.
  [ ("int", .int), ("bool", .bool), ("str", .str), ("float", .float),
    ("None", .none), ("Any", .unknown), ("object", .unknown),
    -- `toAnnotation?` writes the dynamic TOP as `PyAny`; read it back as `.any`, not a user class.
    ("PyAny", .any),
    ("list", .list .any), ("set", .set .any), ("frozenset", .set .any),
    ("dict", .dict .unknown .unknown), ("tuple", .tuple []) ]

/-- Generic containers written `c[...]`, keyed by the name before the bracket. -/
private def containerOf (name : String) (args : List PyType) : Option PyType :=
  -- An explicit `List[Any]` element (⊥) has no inference source, exactly like a bare `list` param, so
  -- it must be the dynamic top `.any`→`PyAny` (a boxed `List PyAny` indexes by a concrete `Int`), not
  -- the stuck `⊥` that leaves `List ?m`. Same reasoning as the bare-`list` base type above.
  let unkToAny (e : PyType) : PyType := if e == .unknown then .any else e
  match name, args with
  | "list", [e] => some (.list (unkToAny e))
  | "set", [e] | "frozenset", [e] => some (.set (unkToAny e))
  | "dict", [k, v] => some (.dict k v)
  -- A `defaultdict`/`Counter` behaves as a dict for inference; only its EMITTED Lean type
  -- differs (`PyDefaultDict`, not `PyDict`), which the codegen annotation reader handles.
  | "defaultdict", [k, v] => some (.dict k v)
  | "tuple", es => some (PyType.ofTupleElts es)
  | "Optional", [e] => some (.opt e)
  | "Union", es => some (PyType.joinAll es)
  | _, _ => none

/-- The `T` of a variadic tuple slice `T, ...`: a two-element tuple whose second element is `...`. -/
private def variadicElem? (slice : Json) : Option Json :=
  if nodeType? slice == some "Tuple" then
    match (slice.getObjValAs? (Array Json) "elts").toOption.getD #[] with
    | #[elem, ellipsis] =>
        if nodeType? ellipsis == some "Constant"
            && (ellipsis.getObjValAs? String "python_literal_kind").toOption == some "ellipsis"
        then some elem else none
    | _ => none
  else none

/-- A `tuple[...]` or `Tuple[...]` annotation written with brackets, of any arity (`tuple[T, ...]`
included). -/
def isTupleAnnotation (json : Json) : Bool :=
  if nodeType? json != some "Subscript" then false else
  match (json.getObjVal? "value").toOption with
  | some v =>
      let head := match nodeType? v with
        | some "Name" => (v.getObjValAs? String "id").toOption
        | some "Attribute" => (v.getObjValAs? String "attr").toOption
        | _ => none
      head.map canonical == some "tuple"
  | none => false

/-- `tuple[T, ...]`: a tuple of any length, which `ofAnnotation` reads as `list[T]`. -/
def isVariadicTupleAnnotation (json : Json) : Bool :=
  isTupleAnnotation json && ((json.getObjVal? "slice").toOption.bind variadicElem?).isSome

/-- Does `json` hold a variadic `tuple[T, ...]` at any depth, as in `list[tuple[T, ...]]`? Such an
annotation fixes no shape for a local or a return: the value decides, as if unannotated. -/
partial def mentionsVariadicTuple (json : Json) : Bool :=
  if isVariadicTupleAnnotation json then true else
  match json with
  | .obj fs => fs.toList.any (fun (_, v) => mentionsVariadicTuple v)
  | .arr xs => xs.any mentionsVariadicTuple
  | _ => false

/-- Read a Python type annotation. Unrecognised shapes are `unknown`, never an error. `anyDynamic`
reads an explicit `Any`/`object` as the dynamic `.any` (a declared return or variable whose values
really are heterogeneous) instead of the gradual "no info" `.unknown`. -/
partial def ofAnnotation (json : Json) (anyDynamic : Bool := false) : PyType :=
  match nodeType? json with
  | some "Name" =>
      match (json.getObjValAs? String "id").toOption with
      | some id => match baseTypes.lookup (canonical id) with
          | some .unknown => if anyDynamic then .any else .unknown
          | some t => t
          | none => .cls id
      | none => .unknown
  -- A string forward reference: `def f(root: "TreeNode")`.
  | some "Constant" =>
      match json.getObjVal? "value" with
      | .ok (.str s) => ofAnnotation (Json.mkObj [("node_type", .str "Name"), ("id", .str s)]) anyDynamic
      -- `...` is a null with its kind named; it claims no type, unlike a literal `None`.
      | .ok .null =>
          if (json.getObjValAs? String "python_literal_kind").toOption == some "ellipsis" then
            .unknown
          else .none
      | _ => .unknown
  -- `typing.List[int]` if the pre-pass left it alone.
  | some "Attribute" =>
      match (json.getObjValAs? String "attr").toOption with
      | some attr => ofAnnotation (Json.mkObj [("node_type", .str "Name"), ("id", .str attr)]) anyDynamic
      | none => .unknown
  -- `X | None`, which is how `Optional[X]` reaches us.
  | some "BinOp" =>
      if (json.getObjValAs? String "op").toOption == some "bitor" then
        match json.getObjVal? "left", json.getObjVal? "right" with
        | .ok l, .ok r => PyType.join (ofAnnotation l anyDynamic) (ofAnnotation r anyDynamic)
        | _, _ => .unknown
      else .unknown
  | some "Subscript" =>
      let name := match json.getObjVal? "value" with
        | .ok v => match nodeType? v with
            | some "Name" => (v.getObjValAs? String "id").toOption
            | some "Attribute" => (v.getObjValAs? String "attr").toOption
            | _ => none
        | _ => none
      -- `Callable[[A, B], R]`: slice is a `Tuple` whose first element is the `List` of argument
      -- annotations and whose second is the return annotation.
      if name == some "Callable" then
        match json.getObjVal? "slice" with
        | .ok slice =>
            if nodeType? slice == some "Tuple" then
              let elts := (slice.getObjValAs? (Array Json) "elts").toOption.getD #[]
              match elts[0]?, elts[1]? with
              | some argsJson, some retJson =>
                  let argAnns := (argsJson.getObjValAs? (Array Json) "elts").toOption.getD #[]
                  .fn (argAnns.toList.map (ofAnnotation · anyDynamic)) (ofAnnotation retJson anyDynamic)
              | _, _ => .unknown
            else .unknown
        | _ => .unknown
      else
        let args := match json.getObjVal? "slice" with
          | .ok slice =>
              if nodeType? slice == some "Tuple" then
                ((slice.getObjValAs? (Array Json) "elts").toOption.getD #[]).toList.map (ofAnnotation · anyDynamic)
              else [ofAnnotation slice anyDynamic]
          | _ => []
        -- `tuple[T, ...]` is a tuple of any length: a sequence of `T`, read like `list[T]`.
        let variadic := match name, (json.getObjVal? "slice").toOption.bind variadicElem? with
          | some n, some elem => if canonical n == "tuple" then some elem else none
          | _, _ => none
        match name, variadic with
        | _, some elem => (containerOf "list" [ofAnnotation elem anyDynamic]).getD .unknown
        | some n, none => (containerOf (canonical n) args).getD .unknown
        | none, none => .unknown
  | _ => .unknown

private def nameAnn (id : String) : Json :=
  Json.mkObj [("node_type", .str "Name"), ("id", .str id)]

private def subscriptAnn (container : String) (args : List Json) : Json :=
  let slice := match args with
    | [a] => a
    | _ => Json.mkObj [("node_type", .str "Tuple"), ("elts", Json.arr args.toArray)]
  Json.mkObj [("node_type", .str "Subscript"), ("value", nameAnn container), ("slice", slice)]

/-- Write a `PyType` back as an annotation node. `none` when the type is not fully known, since
an unknown annotation is worse than no annotation — it would name a type that does not exist. -/
def toAnnotation? (t : PyType) : Option Json := do
  match t with
  -- `.unknown` is "no information" → no annotation (let Lean infer). `.any` is the *known*-dynamic
  -- top type — a genuine union like `[1, "hi", [2]]` should be inferred to `List PyAny`
  | .unknown => none
  | .any => nameAnn "PyAny"
  | .int => nameAnn "int"
  | .bool => nameAnn "bool"
  | .str => nameAnn "str"
  | .float => nameAnn "float"
  | .none => nameAnn "None"
  | .cls n => nameAnn n
  | .list e => subscriptAnn "list" [← toAnnotation? e]
  | .set e => subscriptAnn "set" [← toAnnotation? e]
  | .opt e => subscriptAnn "Optional" [← toAnnotation? e]
  | .dict k v => subscriptAnn "dict" [← toAnnotation? k, ← toAnnotation? v]
  | .tuple es => subscriptAnn "tuple" (← es.mapM toAnnotation?)
  | .fn as r =>
      let argList := Json.mkObj [("node_type", .str "List"),
        ("elts", Json.arr (← as.mapM toAnnotation?).toArray)]
      subscriptAnn "Callable" [argList, ← toAnnotation? r]

end TypeInfer
