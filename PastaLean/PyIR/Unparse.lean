import PastaLean.PyGens.Core.JsonBasic

/-!
# `PyIR.Unparse` — the JSON IR back to Python source

The reverse direction of the transpiler: a deterministic renderer from the JSON IR to Python text,
so a developer can read the IR after any pass as Python instead of as JSON.

The IR is a JSON encoding of CPython's `ast` (node types are `ast` class names, fields mirror `ast`
field names), so the rendering is mostly mechanical. Three things are not:

* **Parenthesisation.** Every compound expression is wrapped in parentheses. This is correct by
  construction — the printed tree can only re-parse to the tree it came from — at the cost of some
  redundant brackets.
* **Illegal identifiers.** Later passes deliberately mint names Python cannot parse (SSA versions
  `x'v1`, generated bindings `p'_ret_1`). `buildNameMap` legalises them `'` → `_` and resolves any
  collision with a numeric suffix, so the map stays injective and the rendering cannot silently
  merge two distinct variables.
* **Type stamps.** Inference writes `_ty`/`_ret_ty` as annotation AST nodes in the same IR shape, so
  they render through the ordinary expression renderer as PEP 484 annotations.

Any `node_type` this file does not know is an `Except.error`, never a silent drop.
-/

open Lean

namespace PastaLean.PyIR

/-! ### Small JSON accessors -/

private def str? : Json → Option String
  | .str s => some s
  | _ => none

/-- A field's value, with an explicit `null` treated as absent. -/
private def field? (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok .null => none
  | .ok v => some v
  | .error _ => none

private def fieldArr (j : Json) (k : String) : Array Json :=
  match field? j k with
  | some (.arr a) => a
  | _ => #[]

private def fieldStr? (j : Json) (k : String) : Option String :=
  (field? j k).bind str?

private def objFields (j : Json) : List (String × Json) :=
  match j with
  | .obj kvs => kvs.toList
  | _ => []

/-! ### Identifier legalisation -/

private def isIdentStart (c : Char) : Bool := c.isAlpha || c == '_' || c.val > 127
private def isIdentCont (c : Char) : Bool := isIdentStart c || c.isDigit

private def isValidIdent (s : String) : Bool :=
  !s.isEmpty && isIdentStart s.front && s.all isIdentCont

/-- Keys whose string value is a (possibly dotted) identifier. -/
private def identKeys : List String := ["id", "name", "arg", "attr", "asname", "rest"]

/-- Every identifier occurring in the IR, in the tree's deterministic traversal order.
Dotted names (`A.B`, a hoisted nested class) contribute one entry per component. -/
private partial def collectIdents (j : Json) (acc : Array String) : Array String :=
  match j with
  | .arr elems => elems.foldl (fun a e => collectIdents e a) acc
  | .obj _ =>
      let kvs := objFields j
      let acc := kvs.foldl (init := acc) fun a (k, v) =>
        if identKeys.contains k then
          match v with
          | .str s => (s.splitOn ".").foldl (fun a p => a.push p) a
          | _ => a
        else if k == "names" || k == "kwd_attrs" then
          match v with
          | .arr es => es.foldl (fun a e => match e with | .str s => a.push s | _ => a) a
          | _ => a
        else if k == "keywords" then
          (objFields v).foldl (fun a (k', _) => if k' == "null" then a else a.push k') a
        else a
      kvs.foldl (fun a (_, v) => collectIdents v a) acc
  | _ => acc

private def sanitiseIdent (s : String) : String :=
  let t := s.map fun c => if isIdentCont c then c else '_'
  if t.isEmpty then "_"
  else if t.front.isDigit then "_" ++ t
  else t

private partial def freshLegal (base : String) (used : Std.HashSet String) (i : Nat) : String :=
  let cand := if i == 0 then base else base ++ "_" ++ toString i
  if used.contains cand then freshLegal base used (i + 1) else cand

/-- Map every Python-illegal identifier in the IR to a legal one, injectively: `'` (and any other
illegal character) becomes `_`, and a name whose legalisation would collide with an existing name
gets a numeric suffix. Legal identifiers map to themselves and are absent from the map. -/
def buildNameMap (ast : Json) : Std.HashMap String String := Id.run do
  let all := collectIdents ast #[]
  let mut seen : Std.HashSet String := {}
  let mut ordered : Array String := #[]
  for n in all do
    unless seen.contains n do
      seen := seen.insert n
      ordered := ordered.push n
  let mut used : Std.HashSet String := {}
  for n in ordered do
    if isValidIdent n then used := used.insert n
  let mut m : Std.HashMap String String := {}
  for n in ordered do
    unless isValidIdent n do
      let pick := freshLegal (sanitiseIdent n) used 0
      used := used.insert pick
      m := m.insert n pick
  return m

/-- Rendering configuration: the identifier map, and whether inferred `_ty`/`_ret_ty` stamps are
rendered as PEP 484 annotations. -/
structure Config where
  names : Std.HashMap String String := {}
  /-- Render inferred type stamps as annotations. -/
  annotations : Bool := true

private def legal (cfg : Config) (n : String) : String := cfg.names.getD n n

private def legalDotted (cfg : Config) (n : String) : String :=
  ".".intercalate ((n.splitOn ".").map (legal cfg))

/-! ### Literals -/

private def hex2 (n : Nat) : String :=
  let digit (k : Nat) : Char := "0123456789abcdef".toList.getD k '0'
  String.ofList [digit (n / 16 % 16), digit (n % 16)]

/-- Escape one character for a `"`-delimited Python string literal. A bare `'` is left alone: an
f-string expression may not contain a backslash before Python 3.12, and an apostrophe inside an
interpolated literal is the common way to hit that. -/
private def escapeChar (c : Char) : String :=
  if c == '\\' then "\\\\"
  else if c == '"' then "\\\""
  else if c == '\n' then "\\n"
  else if c == '\r' then "\\r"
  else if c == '\t' then "\\t"
  else if c.val < 32 || c.val == 127 then "\\x" ++ hex2 c.val.toNat
  else c.toString

private def pyStrLit (s : String) : String :=
  "\"" ++ s.foldl (fun acc c => acc ++ escapeChar c) "" ++ "\""

/-- Escape one character of an f-string's literal (non-interpolated) text. Backslashes are legal
here even before Python 3.12, so both quotes are escaped and the braces doubled. -/
private def escapeFmtChar (c : Char) : String :=
  if c == '{' then "{{"
  else if c == '}' then "}}"
  else if c == '\'' then "\\'"
  else escapeChar c

/-- Pick an f-string delimiter that the rendered body cannot terminate early. The body's literal
text escapes both quotes, so any bare quote in it came from an interpolated expression. -/
private def fstringDelim (body : String) : Option String :=
  let free (d : String) : Bool := (body.splitOn d).length == 1
  if free "\"" then some "\""
  else if free "'''" && !body.endsWith "'" then some "'''"
  else if free "\"\"\"" && !body.endsWith "\"" then some "\"\"\""
  else none

private def renderConstant (j : Json) : Except String String :=
  let kind := fieldStr? j "python_literal_kind"
  if kind == some "ellipsis" then .ok "..."
  else match j.getObjVal? "value" with
    | .error _ => .error "unparse: Constant without 'value'"
    | .ok .null => .ok "None"
    | .ok (.bool b) => .ok (if b then "True" else "False")
    | .ok (.str s) => .ok (pyStrLit s)
    | .ok (.num n) =>
        let s := toString n
        if kind == some "float" && !(s.any (· == '.')) && !(s.any (fun c => c == 'e' || c == 'E'))
        then .ok (s ++ ".0") else .ok s
    | .ok v => .error s!"unparse: unsupported Constant payload {v.compress}"

/-! ### Operators (the inverses of `node_visitor.py`'s tables) -/

private def binOpSym : String → Option String
  | "add" => some "+" | "sub" => some "-" | "mul" => some "*" | "pow" => some "**"
  | "div" => some "/" | "floordiv" => some "//" | "bitor" => some "|" | "bitand" => some "&"
  | "bitxor" => some "^" | "lshift" => some "<<" | "rshift" => some ">>" | "mod" => some "%"
  | "matmul" => some "@"
  | _ => none

/-- `AUGASSIGN_MAP` names the bitwise operators differently from `BINOP_MAP`. -/
private def augOpSym : String → Option String
  | "and" => some "&" | "or" => some "|" | "xor" => some "^"
  | op => binOpSym op

private def cmpOpSym : String → Option String
  | "eq" => some "==" | "ne" => some "!=" | "lt" => some "<" | "le" => some "<="
  | "gt" => some ">" | "ge" => some ">=" | "in" => some "in" | "notin" => some "not in"
  | "is" => some "is" | "isnot" => some "is not"
  | _ => none

private def unaryOpSym : String → Option String
  | "neg" => some "-" | "pos" => some "+" | "not" => some "not " | "invert" => some "~"
  | _ => none

private def pad (ind : Nat) : String := String.ofList (List.replicate (4 * ind) ' ')

/-! ### The renderer -/

mutual

/-- Render an expression. Compound forms come back already parenthesised, so every caller may splice
the result into any expression position without re-deriving precedence. -/
partial def renderExpr (cfg : Config) (j : Json) : Except String String := do
  let some nt := jsonNodeType? j
    | .error s!"unparse: expression node without node_type: {j.compress}"
  match nt with
  | "Constant" => renderConstant j
  | "Name" =>
      let some id := fieldStr? j "id" | .error "unparse: Name without 'id'"
      return legalDotted cfg id
  | "Attribute" =>
      let some v := field? j "value" | .error "unparse: Attribute without 'value'"
      let some attr := fieldStr? j "attr" | .error "unparse: Attribute without 'attr'"
      let base ← renderExpr cfg v
      -- `5 .bit_length()` does not parse; an integer receiver needs brackets.
      let base := if jsonNodeType? v == some "Constant" then "(" ++ base ++ ")" else base
      return base ++ "." ++ legal cfg attr
  | "Subscript" =>
      let some v := field? j "value" | .error "unparse: Subscript without 'value'"
      let some s := field? j "slice" | .error "unparse: Subscript without 'slice'"
      return (← renderExpr cfg v) ++ "[" ++ (← renderSlicePos cfg s) ++ "]"
  | "Call" | "Range" =>
      let some f := field? j "func" | .error s!"unparse: {nt} without 'func'"
      let args ← (fieldArr j "args").mapM (renderExpr cfg)
      let kwargs ← renderKeywords cfg j
      return (← renderExpr cfg f) ++ "(" ++ ", ".intercalate (args.toList ++ kwargs) ++ ")"
  | "List" =>
      let elts ← (fieldArr j "elts").mapM (renderExpr cfg)
      return "[" ++ ", ".intercalate elts.toList ++ "]"
  | "Set" =>
      let elts ← (fieldArr j "elts").mapM (renderExpr cfg)
      -- `{}` is the empty *dict*, so an empty set literal has to be spelled as a call.
      return if elts.isEmpty then "set()" else "{" ++ ", ".intercalate elts.toList ++ "}"
  | "Tuple" =>
      let elts ← (fieldArr j "elts").mapM (renderExpr cfg)
      match elts.toList with
      | [] => return "()"
      | [x] => return "(" ++ x ++ ",)"
      | xs => return "(" ++ ", ".intercalate xs ++ ")"
  | "Dict" =>
      let entries ← (fieldArr j "entries").mapM fun e => do
        match field? e "spread" with
        | some s => return "**" ++ (← renderExpr cfg s)
        | none =>
            let some k := field? e "key" | .error "unparse: Dict entry without 'key'"
            let some v := field? e "value" | .error "unparse: Dict entry without 'value'"
            return (← renderExpr cfg k) ++ ": " ++ (← renderExpr cfg v)
      return "{" ++ ", ".intercalate entries.toList ++ "}"
  | "Starred" =>
      let some v := field? j "value" | .error "unparse: Starred without 'value'"
      return "*" ++ (← renderExpr cfg v)
  | "BinOp" =>
      let some op := fieldStr? j "op" | .error "unparse: BinOp without 'op'"
      let some sym := binOpSym op | .error s!"unparse: unknown binary operator '{op}'"
      let some l := field? j "left" | .error "unparse: BinOp without 'left'"
      let some r := field? j "right" | .error "unparse: BinOp without 'right'"
      return "(" ++ (← renderExpr cfg l) ++ " " ++ sym ++ " " ++ (← renderExpr cfg r) ++ ")"
  | "BoolOp" =>
      let some op := fieldStr? j "op" | .error "unparse: BoolOp without 'op'"
      if op != "and" && op != "or" then
        .error s!"unparse: unknown boolean operator '{op}'"
      else
        let vals ← (fieldArr j "values").mapM (renderExpr cfg)
        return "(" ++ (" " ++ op ++ " ").intercalate vals.toList ++ ")"
  | "UnaryOp" =>
      let some op := fieldStr? j "op" | .error "unparse: UnaryOp without 'op'"
      let some sym := unaryOpSym op | .error s!"unparse: unknown unary operator '{op}'"
      let some v := field? j "operand" | .error "unparse: UnaryOp without 'operand'"
      return "(" ++ sym ++ (← renderExpr cfg v) ++ ")"
  | "Compare" =>
      let some op := fieldStr? j "op" | .error "unparse: Compare without 'op'"
      let some sym := cmpOpSym op | .error s!"unparse: unknown comparison operator '{op}'"
      let some l := field? j "left" | .error "unparse: Compare without 'left'"
      let some r := field? j "right" | .error "unparse: Compare without 'right'"
      return "(" ++ (← renderExpr cfg l) ++ " " ++ sym ++ " " ++ (← renderExpr cfg r) ++ ")"
  | "IfExp" =>
      let some t := field? j "test" | .error "unparse: IfExp without 'test'"
      let some b := field? j "body" | .error "unparse: IfExp without 'body'"
      let some e := field? j "orelse" | .error "unparse: IfExp without 'orelse'"
      return "(" ++ (← renderExpr cfg b) ++ " if " ++ (← renderExpr cfg t)
        ++ " else " ++ (← renderExpr cfg e) ++ ")"
  | "NamedExpr" =>
      let some t := field? j "target" | .error "unparse: NamedExpr without 'target'"
      let some v := field? j "value" | .error "unparse: NamedExpr without 'value'"
      return "(" ++ (← renderExpr cfg t) ++ " := " ++ (← renderExpr cfg v) ++ ")"
  | "Lambda" =>
      let some a := field? j "args" | .error "unparse: Lambda without 'args'"
      let some b := field? j "body" | .error "unparse: Lambda without 'body'"
      -- A lambda parameter cannot carry an annotation.
      let params ← renderArguments cfg false a
      let bodyStr ← renderExpr cfg b
      return if params.isEmpty then "(lambda: " ++ bodyStr ++ ")"
             else "(lambda " ++ params ++ ": " ++ bodyStr ++ ")"
  | "Yield" =>
      match field? j "value" with
      | some v => return "(yield " ++ (← renderExpr cfg v) ++ ")"
      | none => return "(yield)"
  | "YieldFrom" =>
      let some v := field? j "value" | .error "unparse: YieldFrom without 'value'"
      return "(yield from " ++ (← renderExpr cfg v) ++ ")"
  | "ListComp" =>
      let some e := field? j "elt" | .error "unparse: ListComp without 'elt'"
      return "[" ++ (← renderExpr cfg e) ++ (← renderGenerators cfg j) ++ "]"
  | "SetComp" =>
      let some e := field? j "elt" | .error "unparse: SetComp without 'elt'"
      return "{" ++ (← renderExpr cfg e) ++ (← renderGenerators cfg j) ++ "}"
  | "GeneratorExp" =>
      let some e := field? j "elt" | .error "unparse: GeneratorExp without 'elt'"
      return "(" ++ (← renderExpr cfg e) ++ (← renderGenerators cfg j) ++ ")"
  | "DictComp" =>
      let some k := field? j "key" | .error "unparse: DictComp without 'key'"
      let some v := field? j "value" | .error "unparse: DictComp without 'value'"
      return "{" ++ (← renderExpr cfg k) ++ ": " ++ (← renderExpr cfg v)
        ++ (← renderGenerators cfg j) ++ "}"
  | "JoinedStr" => renderJoinedStr cfg j
  | "FormattedValue" =>
      .error "unparse: FormattedValue outside an f-string"
  | "Slice" =>
      .error "unparse: Slice outside a subscript"
  | other => .error s!"unparse: unsupported expression node_type '{other}'"

/-- A subscript index: a bare `Slice` (and a tuple holding one) must stay unbracketed. -/
partial def renderSlicePos (cfg : Config) (j : Json) : Except String String := do
  match jsonNodeType? j with
  | some "Slice" =>
      let lower ← match field? j "lower" with
        | some v => renderExpr cfg v | none => pure ""
      let upper ← match field? j "upper" with
        | some v => renderExpr cfg v | none => pure ""
      match field? j "step" with
      | some s => return lower ++ ":" ++ upper ++ ":" ++ (← renderExpr cfg s)
      | none => return lower ++ ":" ++ upper
  | some "Tuple" =>
      let elts := fieldArr j "elts"
      if elts.any (fun e => jsonNodeType? e == some "Slice") then
        let parts ← elts.mapM (renderSlicePos cfg)
        return ", ".intercalate parts.toList
      else renderExpr cfg j
  | _ => renderExpr cfg j

/-- The `for … in … if …` tail shared by all four comprehension forms. -/
partial def renderGenerators (cfg : Config) (j : Json) : Except String String := do
  let gens ← (fieldArr j "generators").mapM fun g => do
    let some t := field? g "target" | .error "unparse: comprehension without 'target'"
    let some it := field? g "iter" | .error "unparse: comprehension without 'iter'"
    let isAsync := (field? g "is_async").bind (fun v => match v with
      | .bool b => some b | .num n => some (n.mantissa != 0) | _ => none) == some true
    let tStr ← renderExpr cfg t
    let itStr ← renderExpr cfg it
    let head := (if isAsync then " async for " else " for ") ++ tStr ++ " in " ++ itStr
    let ifs ← (fieldArr g "ifs").mapM fun c => do return " if " ++ (← renderExpr cfg c)
    return head ++ String.join ifs.toList
  return String.join gens.toList

/-- Keyword arguments. The IR stores them as an object, so the order is the (deterministic) sorted
key order; the key `"null"` is how `**kwargs` survives `json.dumps`. -/
partial def renderKeywords (cfg : Config) (j : Json) : Except String (List String) := do
  match field? j "keywords" with
  | some kws =>
      (objFields kws).mapM fun (k, v) => do
        if k == "null" then return "**" ++ (← renderExpr cfg v)
        else return legal cfg k ++ "=" ++ (← renderExpr cfg v)
  | none => return []

/-- An f-string. Literal segments escape both quote characters, so the only unescaped quote in the
body comes from an interpolated expression; the delimiter is chosen accordingly. -/
partial def renderJoinedStr (cfg : Config) (j : Json) : Except String String := do
  let parts ← (fieldArr j "values").mapM fun v =>
    match jsonNodeType? v with
    | some "Constant" => do
        let some s := (field? v "value").bind str?
          | .error "unparse: non-string Constant inside an f-string"
        return s.foldl (fun acc c => acc ++ escapeFmtChar c) ""
    | some "FormattedValue" => do
        let some e := field? v "value" | .error "unparse: FormattedValue without 'value'"
        let body ← renderExpr cfg e
        match fieldStr? v "format_spec" with
        | some spec => return "{" ++ body ++ ":" ++ spec ++ "}"
        | none => return "{" ++ body ++ "}"
    | _ => .error s!"unparse: unexpected node inside an f-string: {v.compress}"
  let body := String.join parts.toList
  let some quote := fstringDelim body
    | .error "unparse: no f-string delimiter is safe for this interpolation"
  return "f" ++ quote ++ body ++ quote

/-- One `ast.arg`, with its annotation (source `annotation`, else the inferred `_ty` stamp). -/
partial def renderArg (cfg : Config) (withAnn : Bool) (j : Json) : Except String String := do
  let some nm := fieldStr? j "arg" | .error "unparse: arg node without 'arg'"
  let base := legal cfg nm
  if !withAnn then return base
  match field? j "annotation" with
  | some a => return base ++ ": " ++ (← renderExpr cfg a)
  | none =>
      if cfg.annotations then
        match field? j "_ty" with
        | some t => return base ++ ": " ++ (← renderExpr cfg t)
        | none => return base
      else return base

/-- An `ast.arguments` list: positional-only, positional, `*args`, keyword-only, `**kwargs`. -/
partial def renderArguments (cfg : Config) (withAnn : Bool) (j : Json) : Except String String := do
  let posonly := fieldArr j "posonlyargs"
  let positional := posonly ++ fieldArr j "args"
  let defaults := fieldArr j "defaults"
  let kwonly := fieldArr j "kwonlyargs"
  let kwDefaults := fieldArr j "kw_defaults"
  let nPos := positional.size
  let nDef := defaults.size
  let mut parts : Array String := #[]
  for i in [0:nPos] do
    let mut s ← renderArg cfg withAnn positional[i]!
    -- Defaults bind to the *last* `nDef` positional parameters; the index is only in range there,
    -- so the lookup must stay inside the branch.
    if i + nDef ≥ nPos then
      let d ← renderExpr cfg defaults[i + nDef - nPos]!
      s := s ++ "=" ++ d
    parts := parts.push s
    if posonly.size > 0 && i + 1 == posonly.size then
      parts := parts.push "/"
  match field? j "vararg" with
  | some v =>
      let a ← renderArg cfg withAnn v
      parts := parts.push ("*" ++ a)
  | none => if !kwonly.isEmpty then parts := parts.push "*"
  for i in [0:kwonly.size] do
    let mut s ← renderArg cfg withAnn kwonly[i]!
    -- `kw_defaults` is index-aligned with `kwonlyargs`; `null` means "no default".
    if i < kwDefaults.size then
      match kwDefaults[i]! with
      | .null => pure ()
      | d =>
          let dStr ← renderExpr cfg d
          s := s ++ "=" ++ dStr
    parts := parts.push s
  match field? j "kwarg" with
  | some v =>
      let a ← renderArg cfg withAnn v
      parts := parts.push ("**" ++ a)
  | none => pure ()
  return ", ".intercalate parts.toList

/-- One `match` pattern. -/
partial def renderPattern (cfg : Config) (j : Json) : Except String String := do
  let some nt := jsonNodeType? j
    | .error s!"unparse: pattern without node_type: {j.compress}"
  match nt with
  | "MatchValue" =>
      let some v := field? j "value" | .error "unparse: MatchValue without 'value'"
      renderExpr cfg v
  | "MatchSingleton" =>
      match j.getObjVal? "value" with
      | .ok .null => return "None"
      | .ok (.bool b) => return (if b then "True" else "False")
      | _ => .error "unparse: MatchSingleton with a non-singleton value"
  | "MatchSequence" =>
      let ps ← (fieldArr j "patterns").mapM (renderPattern cfg)
      return "[" ++ ", ".intercalate ps.toList ++ "]"
  | "MatchStar" =>
      match fieldStr? j "name" with
      | some n => return "*" ++ legal cfg n
      | none => return "*_"
  | "MatchMapping" =>
      let keys ← (fieldArr j "keys").mapM (renderExpr cfg)
      let pats ← (fieldArr j "patterns").mapM (renderPattern cfg)
      let mut entries : Array String := #[]
      for i in [0:keys.size] do
        if i < pats.size then
          entries := entries.push (keys[i]! ++ ": " ++ pats[i]!)
      match fieldStr? j "rest" with
      | some r => entries := entries.push ("**" ++ legal cfg r)
      | none => pure ()
      return "{" ++ ", ".intercalate entries.toList ++ "}"
  | "MatchClass" =>
      let some cls := field? j "cls" | .error "unparse: MatchClass without 'cls'"
      let pats ← (fieldArr j "patterns").mapM (renderPattern cfg)
      let kwdPats ← (fieldArr j "kwd_patterns").mapM (renderPattern cfg)
      let kwdAttrs := (fieldArr j "kwd_attrs").filterMap str?
      let mut kws : Array String := #[]
      for i in [0:kwdAttrs.size] do
        if i < kwdPats.size then
          kws := kws.push (legal cfg kwdAttrs[i]! ++ "=" ++ kwdPats[i]!)
      return (← renderExpr cfg cls) ++ "("
        ++ ", ".intercalate (pats.toList ++ kws.toList) ++ ")"
  | "MatchAs" =>
      match field? j "pattern", fieldStr? j "name" with
      | none, none => return "_"
      | none, some n => return legal cfg n
      | some p, some n => return "(" ++ (← renderPattern cfg p) ++ " as " ++ legal cfg n ++ ")"
      | some p, none => renderPattern cfg p
  | "MatchOr" =>
      let ps ← (fieldArr j "patterns").mapM (renderPattern cfg)
      return "(" ++ " | ".intercalate ps.toList ++ ")"
  | other => .error s!"unparse: unsupported pattern node_type '{other}'"

/-- A statement list at indentation `ind`, with an explicit `pass` when it would otherwise be empty
(a block of nothing but comments is not a Python block). -/
partial def renderBody (cfg : Config) (ind : Nat) (stmts : Array Json) :
    Except String (Array String) := do
  let mut out : Array String := #[]
  for s in stmts do
    out := out ++ (← renderStmt cfg ind s)
  if stmts.all (fun s => jsonNodeType? s == some "Comment") then
    out := out.push (pad ind ++ "pass")
  return out

/-- The `: T` suffix for an assignment target, from the inferred `_ty` stamp or the source
`_decl_ty` the visitor preserved. -/
partial def renderTargetAnn (cfg : Config) (stmt target : Json) : Except String String := do
  let ty? := (if cfg.annotations then field? target "_ty" else none).orElse fun _ =>
    field? stmt "_decl_ty"
  match ty? with
  | some t => return ": " ++ (← renderExpr cfg t)
  | none => return ""

/-- Render one statement as a block of already-indented lines. -/
partial def renderStmt (cfg : Config) (ind : Nat) (j : Json) : Except String (Array String) := do
  let ip := pad ind
  let some nt := jsonNodeType? j
    | .error s!"unparse: statement without node_type: {j.compress}"
  match nt with
  | "Comment" =>
      let text := (fieldStr? j "text").getD ""
      return #[if text.isEmpty then ip ++ "#" else ip ++ "# " ++ text]
  | "DocString" =>
      let text := (fieldStr? j "text").getD ""
      -- Keep a triple-quoted docstring readable where that cannot change its content; otherwise
      -- fall back to a fully escaped single-line literal.
      let tripleSafe := (text.splitOn "\"\"\"").length == 1 && !text.endsWith "\""
        && !(text.any (· == '\\')) && !(text.any (· == '\r'))
      if tripleSafe then
        match text.splitOn "\n" with
        | [one] => return #[ip ++ "\"\"\"" ++ one ++ "\"\"\""]
        | first :: rest =>
            let rest := rest.toArray
            let mut out := #[ip ++ "\"\"\"" ++ first]
            for i in [0:rest.size] do
              -- Continuation lines keep their own indentation: adding any would change the text.
              out := out.push (if i + 1 == rest.size then rest[i]! ++ "\"\"\"" else rest[i]!)
            return out
        | [] => return #[ip ++ "\"\"\"\"\"\""]
      else return #[ip ++ pyStrLit text]
  | "Pass" => return #[ip ++ "pass"]
  | "Break" => return #[ip ++ "break"]
  | "Continue" => return #[ip ++ "continue"]
  | "HeapPrelude" => return #[ip ++ "# <HeapPrelude>"]
  | "Expr" =>
      let some v := field? j "value" | .error "unparse: Expr without 'value'"
      return #[ip ++ (← renderExpr cfg v)]
  | "Return" =>
      match field? j "value" with
      | some v => return #[ip ++ "return " ++ (← renderExpr cfg v)]
      | none => return #[ip ++ "return"]
  | "Delete" =>
      let ts ← (fieldArr j "targets").mapM (renderExpr cfg)
      return #[ip ++ "del " ++ ", ".intercalate ts.toList]
  | "Global" | "Nonlocal" =>
      let names := (fieldArr j "names").filterMap str? |>.map (legal cfg)
      let kw := if nt == "Global" then "global " else "nonlocal "
      return #[ip ++ kw ++ ", ".intercalate names.toList]
  | "Assert" =>
      let some t := field? j "test" | .error "unparse: Assert without 'test'"
      match field? j "msg" with
      | some m => return #[ip ++ "assert " ++ (← renderExpr cfg t) ++ ", " ++ (← renderExpr cfg m)]
      | none => return #[ip ++ "assert " ++ (← renderExpr cfg t)]
  | "Raise" =>
      match field? j "exc" with
      | none => return #[ip ++ "raise"]
      | some e =>
          let head := ip ++ "raise " ++ (← renderExpr cfg e)
          match field? j "cause" with
          | some c => return #[head ++ " from " ++ (← renderExpr cfg c)]
          | none => return #[head]
  | "Assign" =>
      let some v := field? j "value" | .error "unparse: Assign without 'value'"
      match field? j "target" with
      | some t =>
          let ann ← renderTargetAnn cfg j t
          return #[ip ++ (← renderExpr cfg t) ++ ann ++ " = " ++ (← renderExpr cfg v)]
      | none =>
          let ts ← (fieldArr j "targets").mapM (renderExpr cfg)
          if ts.isEmpty then
            .error "unparse: Assign without a target"
          else
            return #[ip ++ String.join (ts.toList.map (· ++ " = ")) ++ (← renderExpr cfg v)]
  | "AnnAssign" =>
      let some t := field? j "target" | .error "unparse: AnnAssign without 'target'"
      let some a := field? j "annotation" | .error "unparse: AnnAssign without 'annotation'"
      let head := ip ++ (← renderExpr cfg t) ++ ": " ++ (← renderExpr cfg a)
      match field? j "value" with
      | some v => return #[head ++ " = " ++ (← renderExpr cfg v)]
      | none => return #[head]
  | "AugAssign" =>
      let some t := field? j "target" | .error "unparse: AugAssign without 'target'"
      let some v := field? j "value" | .error "unparse: AugAssign without 'value'"
      let some op := fieldStr? j "op" | .error "unparse: AugAssign without 'op'"
      let some sym := augOpSym op | .error s!"unparse: unknown augmented operator '{op}'"
      return #[ip ++ (← renderExpr cfg t) ++ " " ++ sym ++ "= " ++ (← renderExpr cfg v)]
  | "If" =>
      let some t := field? j "test" | .error "unparse: If without 'test'"
      let mut out := #[ip ++ "if " ++ (← renderExpr cfg t) ++ ":"]
      out := out ++ (← renderBody cfg (ind + 1) (fieldArr j "body"))
      let orelse := fieldArr j "orelse"
      unless orelse.isEmpty do
        out := out.push (ip ++ "else:")
        out := out ++ (← renderBody cfg (ind + 1) orelse)
      return out
  | "While" =>
      let some t := field? j "test" | .error "unparse: While without 'test'"
      let mut out := #[ip ++ "while " ++ (← renderExpr cfg t) ++ ":"]
      out := out ++ (← renderBody cfg (ind + 1) (fieldArr j "body"))
      let orelse := fieldArr j "orelse"
      unless orelse.isEmpty do
        out := out.push (ip ++ "else:")
        out := out ++ (← renderBody cfg (ind + 1) orelse)
      return out
  | "For" =>
      let some t := field? j "target" | .error "unparse: For without 'target'"
      let some it := field? j "iter" | .error "unparse: For without 'iter'"
      let mut out := #[ip ++ "for " ++ (← renderExpr cfg t) ++ " in " ++ (← renderExpr cfg it) ++ ":"]
      out := out ++ (← renderBody cfg (ind + 1) (fieldArr j "body"))
      let orelse := fieldArr j "orelse"
      unless orelse.isEmpty do
        out := out.push (ip ++ "else:")
        out := out ++ (← renderBody cfg (ind + 1) orelse)
      return out
  | "With" =>
      let items ← (fieldArr j "items").mapM fun it => do
        let some ce := field? it "context_expr" | .error "unparse: withitem without 'context_expr'"
        let base ← renderExpr cfg ce
        match field? it "optional_vars" with
        | some v => return base ++ " as " ++ (← renderExpr cfg v)
        | none => return base
      let mut out := #[ip ++ "with " ++ ", ".intercalate items.toList ++ ":"]
      out := out ++ (← renderBody cfg (ind + 1) (fieldArr j "body"))
      return out
  | "Try" =>
      let handlers := fieldArr j "handlers"
      let finalbody := fieldArr j "finalbody"
      let mut out := #[ip ++ "try:"]
      out := out ++ (← renderBody cfg (ind + 1) (fieldArr j "body"))
      for h in handlers do
        let head := ip ++ "except"
        let head ← match field? h "type" with
          | some t => pure (head ++ " " ++ (← renderExpr cfg t))
          | none => pure head
        let head := match fieldStr? h "name" with
          | some n => head ++ " as " ++ legal cfg n
          | none => head
        out := out.push (head ++ ":")
        out := out ++ (← renderBody cfg (ind + 1) (fieldArr h "body"))
      let orelse := fieldArr j "orelse"
      unless orelse.isEmpty do
        out := out.push (ip ++ "else:")
        out := out ++ (← renderBody cfg (ind + 1) orelse)
      -- A `try` needs at least one handler or a `finally`; an empty `finally` is the neutral filler.
      if !finalbody.isEmpty || handlers.isEmpty then
        out := out.push (ip ++ "finally:")
        out := out ++ (← renderBody cfg (ind + 1) finalbody)
      return out
  | "Match" =>
      let some subj := field? j "subject" | .error "unparse: Match without 'subject'"
      let mut out := #[ip ++ "match " ++ (← renderExpr cfg subj) ++ ":"]
      for c in fieldArr j "cases" do
        let some p := field? c "pattern" | .error "unparse: match_case without 'pattern'"
        let head := pad (ind + 1) ++ "case " ++ (← renderPattern cfg p)
        let head ← match field? c "guard" with
          | some g => pure (head ++ " if " ++ (← renderExpr cfg g))
          | none => pure head
        out := out.push (head ++ ":")
        out := out ++ (← renderBody cfg (ind + 2) (fieldArr c "body"))
      return out
  | "Import" =>
      let names ← (fieldArr j "names").mapM fun a => do
        let some n := fieldStr? a "name" | .error "unparse: alias without 'name'"
        match fieldStr? a "asname" with
        | some asn => return legalDotted cfg n ++ " as " ++ legal cfg asn
        | none => return legalDotted cfg n
      return #[ip ++ "import " ++ ", ".intercalate names.toList]
  | "ImportFrom" =>
      let level := match field? j "level" with
        | some (.num n) => n.mantissa.toNat
        | _ => 0
      let modName := match fieldStr? j "module" with
        | some m => legalDotted cfg m
        | none => ""
      let names ← (fieldArr j "names").mapM fun a => do
        let some n := fieldStr? a "name" | .error "unparse: alias without 'name'"
        let n := if n == "*" then "*" else legalDotted cfg n
        match fieldStr? a "asname" with
        | some asn => return n ++ " as " ++ legal cfg asn
        | none => return n
      let dots := String.ofList (List.replicate level '.')
      return #[ip ++ "from " ++ dots ++ modName ++ " import " ++ ", ".intercalate names.toList]
  | "FunctionDef" =>
      let some nm := fieldStr? j "name" | .error "unparse: FunctionDef without 'name'"
      let some a := field? j "args" | .error "unparse: FunctionDef without 'args'"
      let mut out : Array String := #[]
      for d in fieldArr j "decorator_list" do
        out := out.push (ip ++ "@" ++ (← renderExpr cfg d))
      let ret ← match field? j "returns" with
        | some r => pure (" -> " ++ (← renderExpr cfg r))
        | none =>
            if cfg.annotations then
              match field? j "_ret_ty" with
              | some r => pure (" -> " ++ (← renderExpr cfg r))
              | none => pure ""
            else pure ""
      out := out.push (ip ++ "def " ++ legalDotted cfg nm
        ++ "(" ++ (← renderArguments cfg true a) ++ ")" ++ ret ++ ":")
      out := out ++ (← renderBody cfg (ind + 1) (fieldArr j "body"))
      return out
  | "ClassDef" =>
      let some nm := fieldStr? j "name" | .error "unparse: ClassDef without 'name'"
      let mut out : Array String := #[]
      for d in fieldArr j "decorator_list" do
        out := out.push (ip ++ "@" ++ (← renderExpr cfg d))
      let bases ← (fieldArr j "bases").mapM (renderExpr cfg)
      let head := ip ++ "class " ++ legalDotted cfg nm
        ++ (if bases.isEmpty then "" else "(" ++ ", ".intercalate bases.toList ++ ")") ++ ":"
      out := out.push head
      let bp := pad (ind + 1)
      let mut bodyLines : Array String := #[]
      match fieldStr? j "docstring" with
      | some doc =>
          bodyLines := bodyLines ++ (← renderStmt cfg (ind + 1)
            (Json.mkObj [("node_type", .str "DocString"), ("text", .str doc)]))
      | none => pure ()
      -- Only fields the class BODY declares are re-emitted here; a field harvested from a method's
      -- `self.x = …` (`init`, no `decl`/`default`) is already written by that method.
      for f in fieldArr j "fields" do
        let some fname := fieldStr? f "name" | .error "unparse: class field without 'name'"
        let ann? := (field? f "decl").orElse fun _ =>
          if cfg.annotations then field? f "annotation" else none
        let hasDecl := (field? f "decl").isSome
        let def? := field? f "default"
        if hasDecl || def?.isSome then
          let annStr ← match ann? with
            | some a => pure (": " ++ (← renderExpr cfg a))
            | none => pure ""
          let defStr ← match def? with
            | some d => pure (" = " ++ (← renderExpr cfg d))
            | none => pure ""
          bodyLines := bodyLines.push (bp ++ legal cfg fname ++ annStr ++ defStr)
      for m in fieldArr j "methods" do
        bodyLines := bodyLines ++ (← renderStmt cfg (ind + 1) m)
      if bodyLines.isEmpty then bodyLines := #[bp ++ "pass"]
      return out ++ bodyLines
  | other => .error s!"unsupported statement node_type '{other}'"

end

/-- Render an IR module as Python source. `annotations` (default on) also renders the inferred
`_ty`/`_ret_ty` stamps as PEP 484 annotations; source-written annotations are always rendered. -/
def unparseModule (ast : Json) (annotations : Bool := true) : Except String String := do
  let cfg : Config := { names := buildNameMap ast, annotations }
  let lines ←
    if jsonNodeType? ast == some "Module" then
      renderBody cfg 0 (fieldArr ast "body")
    else
      renderStmt cfg 0 ast
  return String.intercalate "\n" lines.toList ++ "\n"

end PastaLean.PyIR
