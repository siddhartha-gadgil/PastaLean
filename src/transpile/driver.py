import copy
import json
import ast
import atexit
import builtins
import re
from pathlib import Path
import subprocess
import logging

from .node_visitor import *
from .toplevel_state import (
    annotate_main_entrypoint,
    annotate_toplevel_state,
    annotate_if_assigned_names,
    is_library_mutator_call,
    set_mutating_methods,
    set_library_mutator_members,
    _MUTATING_METHODS,
    _target_assigned_names,
    _is_main_guard_test,
)
from .contract_passta import CONTRACT_FUNCS as PASSTA_STAR_MEMBERS
from .stateful_iter import rewrite_stateful_iterators, resolve_call_only_aliases
from ..backend import LeanBackendClient
from ..paths import LIBRARIES_DIR, REPO_ROOT
from ..pysyntax import called_functions, strip_contract_decorators

logger = logging.getLogger(__name__)

def get_supported_libraries():
    # Read directory names from the Libraries folder to determine supported libraries
    libraries_path = LIBRARIES_DIR
    if not libraries_path.exists() or not libraries_path.is_dir():
        logger.warning("Libraries directory not found at %s; no libraries will be supported.", libraries_path)
        return set()
    return {f.name for f in libraries_path.iterdir() if f.is_dir()}

SUPPORTED_LIBRARY_IMPORTS = get_supported_libraries()

# Backwards-compatible Python module names for the PASSTA contract shim. The Lean library lives
# under `Libraries/passta`, while Python examples may import `contracts` or `contract_passta`.
LIBRARY_IMPORT_ALIASES = {
    "contracts": "passta",
    "contract_passta": "passta",
}

# Type-only / compile-time modules: they contribute nothing at runtime (their names live in
# annotations, which the type-alias erasure pass above normalises to builtin generics). They are neither
# library-mapped nor real cross-file Lean modules, so they must be dropped entirely.
TYPE_ONLY_IMPORTS = {"typing", "typing_extensions", "__future__"}

# Numeric lowering mode sent to the Lean backend: "exact" → Python float becomes Lean ℚ
# (provable + computable); "approx" → Float (fast, runnable). Set per backend send.
_NUMERIC_MODE = "exact"
_BEST_EFFORT = False
# Run-twin suffix (`--mode both`): "'rn" while emitting the runnable twin of a declaration, "" for
# the single-version modes. `_USER_NAMES` lists the user functions/classes whose references the
# backend suffixes in a twin (so `foo'rn` calls `bar'rn`, builds `CNN'rn`).
_RUN_SUFFIX = ""
_USER_NAMES = []

# Opt-in reference semantics (`--heap`): when True, class instances and mutable containers become
# heap-allocated refs (real Python aliasing) via the heap monad, instead of value semantics. Set per
# `translate_to_lean` call and sent to the backend on every request.
_HEAP_MODE = False

# Generic-element library conversion (`--generic-element α`): the name the backend emits in place of
# `PyAny`, so an unannotated container in a *library* module (`heapq`) becomes `List α` over a bound
# element type rather than being pinned to the dynamic top type. `None` = off. Set per
# `translate_to_lean` call and sent to the backend on every request.
_GENERIC_ELEMENT = None

# Library conversion (`pastalean library`): the namespace the module is emitted into. A module that
# lives INSIDE `Libraries` cannot `import Libraries`, nor the `PastaLean` root (which imports
# `Libraries`) — either way a cycle — so the preamble narrows to `PastaLean.PyAPI`, the runtime
# alone. `None` = a normal user program (`PastaLean.User.Root`, full imports).
_LIBRARY_NAMESPACE = None

# Statements the most recent `translate_to_json` degraded to `pyUnsupported(...)` under best-effort.
_LAST_UNSUPPORTED = []

# Submodules of a supported library that act as nested namespaces (e.g. `scipy.special`). Their
# members all flatten into the top-level library's registry, so importing the submodule (e.g.
# `from scipy import special`) binds a *module*-kind name that resolves `special.factorial`.
LIBRARY_SUBMODULES = {
    "scipy": {"special", "constants", "stats", "linalg"},
}


def _supported_library_root(module_name):
    """Top-level package of `module_name` if it (or its root) is a supported library, else None.
    e.g. `scipy.special` -> `scipy`, `numpy` -> `numpy`, `os.path` -> None."""
    if not isinstance(module_name, str) or not module_name:
        return None
    root = module_name.split(".")[0]
    root = LIBRARY_IMPORT_ALIASES.get(root, root)
    return root if root in SUPPORTED_LIBRARY_IMPORTS else None

COMMENT_PLACEHOLDER_RE = re.compile(
    r"^(?P<indent>\s*)(?:let|def)\s+__PastaLean_comment_(?P<id>\d+)\b.*$"
)

class ASTToJsonLeanVisitor(ASTToJsonLeanVisitorBase):
    """Concrete visitor; all translation logic lives in the base class."""
    pass

def configure_logging(verbose: bool) -> None:
    """Configure CLI logging, keeping normal runs quiet unless verbose is enabled."""
    level = logging.DEBUG if verbose else logging.WARNING
    logging.basicConfig(level=level, format="%(levelname)s: %(message)s")


def _node_type(node):
    return node.get("node_type") if isinstance(node, dict) else None


def _walk_json_nodes(node, *, skip_nested_function_bodies=False):
    if isinstance(node, dict):
        yield node
        node_type = node.get("node_type")
        for key, value in node.items():
            if skip_nested_function_bodies and node_type == "FunctionDef" and key == "body":
                continue
            yield from _walk_json_nodes(value, skip_nested_function_bodies=skip_nested_function_bodies)
    elif isinstance(node, list):
        for item in node:
            yield from _walk_json_nodes(item, skip_nested_function_bodies=skip_nested_function_bodies)


def _comment_node_map(node):
    comments = {}
    for subnode in _walk_json_nodes(node):
        node_type = _node_type(subnode)
        if node_type not in {"Comment", "DocString"}:
            continue
        comment_id = subnode.get("comment_id")
        if comment_id is not None:
            comments[str(comment_id)] = subnode
    return comments


def _lean_comment_lines(comment_node, indent):
    text = str(comment_node.get("text", ""))
    if _node_type(comment_node) == "DocString":
        safe_lines = [line.replace("-/", "- /") for line in text.splitlines()] or [""]
        return [f"{indent}/-", *[f"{indent}{line}" for line in safe_lines], f"{indent}-/"]
    body = text.replace("\n", " ").replace("\r", " ").strip()
    return [f"{indent}-- {body}" if body else f"{indent}--"]


def _inject_comments_into_lean(ast_json, lean_code):
    comment_map = _comment_node_map(ast_json)
    if not comment_map:
        return lean_code
    output_lines = []
    for line in lean_code.splitlines():
        match = COMMENT_PLACEHOLDER_RE.match(line)
        if match is None:
            output_lines.append(line)
            continue
        comment_node = comment_map.get(match.group("id"))
        if comment_node is None:
            output_lines.append(line)
            continue
        output_lines.extend(_lean_comment_lines(comment_node, match.group("indent")))
    return "\n".join(output_lines)


def _direct_comment_code(ast_json):
    return "\n".join(_lean_comment_lines(ast_json, ""))


def _join_command_parts(parts):
    """Join generated top-level parts, attaching leading comments to the next part.

    `parts` is a list of `(is_comment, text)`. A comment is followed by a single newline
    so it sits directly above the next declaration; declarations are separated by a blank
    line. This avoids a stray blank line after every comment.
    """
    out = ""
    for is_comment, text in parts:
        if not text:
            continue
        if not out:
            out = text
        elif out.endswith("\n"):
            # Previous part was a comment: glue this part directly beneath it.
            out += text
        else:
            out += "\n\n" + text
        if is_comment:
            out += "\n"
    return out


def _lean_module_path(python_module):
    """Map a dotted Python module path to a Lean module path.

    Lean requires each component of a module path to start uppercase (this is how Lean
    resolves `import` to a file and is enforced by Mathlib's linter). We capitalize the
    first letter of every dotted segment and leave the rest — including underscores —
    intact, so the mapping is deterministic and reversible:
        `mymodule`         -> `Mymodule`
        `pkg.sub_pkg.mod`  -> `Pkg.Sub_pkg.Mod`
    Both the importing and the defining file compute this identically, which matters
    because we translate one file at a time and never see the other.
    """
    segments = [seg for seg in python_module.split(".") if seg]
    capitalized = [seg[:1].upper() + seg[1:] for seg in segments]
    return ".".join(capitalized)


def _crossfile_import_lines(body):
    """Build the Lean `import` lines for non-library cross-file imports.

    Library imports (`math`, `numpy`, ...) are handled by symbol mapping and skipped here.
    Both `import a.b` and `from a.b import f, g` become `import A.B`: a translated module
    emits its definitions at the top level (not inside a per-file namespace), and Lean
    makes a module's top-level definitions globally available after `import` — so no `open`
    is needed and the imported names are already unqualified, matching Python's
    `from ... import`. Private (`_`-prefixed) definitions stay non-importable.

    Imports must appear at the very top of a Lean file, so these lines are assembled into
    the preamble rather than emitted per-statement by the backend.
    """
    import_lines = []
    seen_imports = set()

    def add_import(lean_path):
        if lean_path and lean_path not in seen_imports:
            seen_imports.add(lean_path)
            import_lines.append(f"import {lean_path}")

    for stmt in body:
        if not isinstance(stmt, dict):
            continue
        node_type = stmt.get("node_type")
        if node_type == "Import":
            for alias_node in stmt.get("names", []):
                if not isinstance(alias_node, dict):
                    continue
                module_name = alias_node.get("name")
                if not isinstance(module_name, str):
                    continue
                # Skip library modules (reached as `Libraries.math.…`) and foreign ones (`random`
                # has no Lean module; emitting `import Random` breaks the file).
                top = module_name.split(".")[0]
                if top in SUPPORTED_LIBRARY_IMPORTS or top in TYPE_ONLY_IMPORTS:
                    continue
                if alias_node.get("foreign"):
                    continue
                add_import(_lean_module_path(module_name))
        elif node_type == "ImportFrom":
            module_name = stmt.get("module")
            if not isinstance(module_name, str) or not module_name:
                continue
            if (
                _supported_library_root(module_name) is not None
                or module_name.split(".")[0] in TYPE_ONLY_IMPORTS
                or stmt.get("foreign")
            ):
                continue
            add_import(_lean_module_path(module_name))

    return import_lines


def _collect_scope_function_defs(body):
    """Collect the `FunctionDef` nodes that live in a single Python scope.

    A `def` nested inside an `if`/`for`/`while`/`try`/`with` block is still in the *same*
    scope (those compound statements do not introduce a scope in Python), so effect analysis
    must see it — e.g. the harness wraps bare top-level code under `if __name__ == "__main__":`,
    which nests the program's functions one level deep. We descend through compound statements
    but stop at scope boundaries (`FunctionDef`/`AsyncFunctionDef`/`ClassDef`/`Lambda`), whose
    own bodies form separate scopes handled by recursion.
    """
    found = []

    def walk(node):
        if isinstance(node, dict):
            node_type = node.get("node_type")
            if node_type == "FunctionDef":
                found.append(node)
                return  # separate scope: do not descend into its body
            if node_type in {"AsyncFunctionDef", "ClassDef", "Lambda"}:
                return  # separate scopes, not handled by this collector
            for value in node.values():
                walk(value)
        elif isinstance(node, list):
            for item in node:
                walk(item)

    for stmt in body:
        walk(stmt)
    return found


def _body_has_direct_exception_syntax(body):
    for stmt in body:
        for node in _walk_json_nodes(stmt, skip_nested_function_bodies=True):
            if _node_type(node) in {"Try", "Raise"}:
                return True
            if _node_type(node) == "Call" and _is_raising_library_call(node.get("func")):
                return True
            # An operation `annotate_raising_operations` marked raises like a `raise` statement does.
            if node.get("_raising_op"):
                return True
    return False


#: Library modules whose members are `IO` (global mutable state), so a call to one makes its
#: enclosing function IO-effectful exactly as `input()` does. Populated from the Lean registry
#: (`Libraries.ioEffectfulLibraries`) via the `libraryInfo` backend task — the fact is DECLARED by
#: the library, never duplicated here. Empty until the backend is reachable, which is safe: the
#: worst case is a missed effect annotation, the same as before the query existed.
_IO_EFFECTFUL_LIBRARIES: set[str] = set()

#: Library members (`"json.loads"`) that can raise, from `Libraries.raisingLibraryMembers`: a call to
#: one is an exception effect, like a `raise`.
_RAISING_LIBRARY_MEMBERS: set[str] = set()

#: Module -> every member name it declares, from `Libraries.libraryMembers`. What `from <lib> import
#: *` binds (`_library_star_members`). Empty until the backend is reachable, which binds nothing —
#: exactly what the previous `importlib` lookup did for an uninstalled package.
_LIBRARY_MEMBERS: dict[str, frozenset[str]] = {}


def refresh_library_info(client):
    """Pull library facts from the Lean registry once per backend process."""
    global _IO_EFFECTFUL_LIBRARIES, _RAISING_LIBRARY_MEMBERS, _LIBRARY_MEMBERS
    try:
        info = client.library_info()
    except Exception:  # noqa: BLE001  (a missing enrichment must never break translation)
        return
    names = info.get("ioEffectfulLibraries")
    if isinstance(names, list):
        _IO_EFFECTFUL_LIBRARIES = {n for n in names if isinstance(n, str)}
    raising = info.get("raisingLibraryMembers")
    if isinstance(raising, list):
        _RAISING_LIBRARY_MEMBERS = {n for n in raising if isinstance(n, str)}
    mutators = info.get("builtinMutatorNames")
    if isinstance(mutators, list):
        set_mutating_methods([n for n in mutators if isinstance(n, str)])
    members = info.get("libraryMembers")
    if isinstance(members, dict):
        _LIBRARY_MEMBERS = {
            mod: frozenset(n for n in names if isinstance(n, str))
            for mod, names in members.items()
            if isinstance(names, list)
        }
    lib_mutators = info.get("libraryMutatorMembers")
    if isinstance(lib_mutators, list):
        set_library_mutator_members([n for n in lib_mutators if isinstance(n, str)])


def _is_raising_library_call(func):
    """A `json.loads(...)`-style call to a library member that can raise."""
    return (
        isinstance(func, dict)
        and f"{func.get('library_module')}.{func.get('library_member')}" in _RAISING_LIBRARY_MEMBERS
    )


def _is_io_effectful_library_call(func):
    """A `random.randint(...)`-style call: resolved to a library whose members live in `IO`."""
    return (
        isinstance(func, dict)
        and func.get("library_module") in _IO_EFFECTFUL_LIBRARIES
    )


def _body_has_direct_io_syntax(body):
    for stmt in body:
        for node in _walk_json_nodes(stmt, skip_nested_function_bodies=True):
            if _node_type(node) != "Call":
                continue
            func = node.get("func")
            if _is_io_effectful_library_call(func):
                return True
            if (
                isinstance(func, dict)
                and func.get("node_type") == "Name"
            ):
                func_id = func.get("id")
                # In prove mode, print() is a noop and doesn't count as IO
                if func_id == "input":
                    return True
                elif func_id == "print" and _NUMERIC_MODE != "exact":
                    return True
    return False


def _body_calls_known_functions(body, known_names):
    called = set()
    for stmt in body:
        for node in _walk_json_nodes(stmt, skip_nested_function_bodies=True):
            if _node_type(node) != "Call":
                continue
            func = node.get("func")
            if isinstance(func, dict) and func.get("node_type") == "Name":
                func_name = func.get("id")
                if func_name in known_names:
                    called.add(func_name)
    return called


def _annotate_calls(node, effectful_names):
    if isinstance(node, dict):
        if node.get("node_type") == "Call":
            func = node.get("func")
            if isinstance(func, dict) and func.get("node_type") == "Name" and func.get("id") in effectful_names:
                node["effect_mode"] = "except"
            elif _is_raising_library_call(func):
                node["effect_mode"] = "except"
        node_type = node.get("node_type")
        for key, value in node.items():
            if node_type == "FunctionDef" and key == "body":
                continue
            _annotate_calls(value, effectful_names)
    elif isinstance(node, list):
        for item in node:
            _annotate_calls(item, effectful_names)


def _annotate_calls_with_mode(node, effectful_names, effect_mode):
    if isinstance(node, dict):
        if node.get("node_type") == "Call":
            func = node.get("func")
            if isinstance(func, dict) and func.get("node_type") == "Name" and func.get("id") in effectful_names:
                node.setdefault("effect_mode", effect_mode)
        node_type = node.get("node_type")
        for key, value in node.items():
            if node_type == "FunctionDef" and key == "body":
                continue
            _annotate_calls_with_mode(value, effectful_names, effect_mode)
    elif isinstance(node, list):
        for item in node:
            _annotate_calls_with_mode(item, effectful_names, effect_mode)


def _annotate_direct_io_calls(node):
    if isinstance(node, dict):
        if node.get("node_type") == "Call":
            func = node.get("func")
            if _is_io_effectful_library_call(func):
                node.setdefault("effect_mode", "io")
            elif (
                isinstance(func, dict)
                and func.get("node_type") == "Name"
            ):
                func_id = func.get("id")
                # In prove mode, print() is a noop (pyPrintNoop) and doesn't require IO in the type
                # input() and print() always need IO effect marking
                # (even in exact mode where they use PyProofM instead of IO)
                if func_id == "input":
                    node.setdefault("effect_mode", "io")
                elif func_id == "print":
                    node.setdefault("effect_mode", "io")
        node_type = node.get("node_type")
        for key, value in node.items():
            if node_type == "FunctionDef" and key == "body":
                continue
            _annotate_direct_io_calls(value)
    elif isinstance(node, list):
        for item in node:
            _annotate_direct_io_calls(item)


#: Partial operations that the runtime evaluates as total functions: where Python raises they return a
#: default value and log a line, so a `try` around one never sees the exception. A program can tell the
#: difference only where something observes the exception, so `annotate_raising_operations` marks these
#: operations there and code generation emits their raising forms.
_RAISING_BINOPS = frozenset({"floordiv", "mod", "div"})
_RAISING_AUGOPS = frozenset({"floordiv", "mod"})
_RAISING_CASTS = frozenset({"int", "float", "__pl_first"})

#: Calls whose lowering awaits an argument in place, so an operation marked inside such an argument is
#: awaited where the program evaluates it: the builtins that lower to one runtime function applied to
#: their arguments, and the statement methods that rebuild their receiver. `str(...)` is left out: its
#: lowering binds an argument that carries an effect a second time.
_AWAITING_CALLEES = frozenset({"print", "len", "abs"}) | _RAISING_CASTS
_AWAITING_METHODS = frozenset({"append", "add"})


def _is_string_format(binop):
    """`"%d items" % n`: `%` on a string literal formats, it never takes a remainder."""
    left = binop.get("left")
    return isinstance(left, dict) and (
        left.get("node_type") == "JoinedStr"
        or (left.get("node_type") == "Constant" and isinstance(left.get("value"), str))
    )


def _is_non_finite_float_literal(call):
    """`float("inf")` and the like: code generation lowers them to a constant, so there is no parse
    that could fail. Mirrors `nonFiniteFloatLiteral?` in `PyGens/Basic.lean`."""
    func = call.get("func")
    args = call.get("args") or []
    if not (isinstance(func, dict) and func.get("id") == "float" and args):
        return False
    arg = args[0]
    if not (isinstance(arg, dict) and arg.get("node_type") == "Constant"
            and isinstance(arg.get("value"), str)):
        return False
    text = arg["value"].lower().strip()
    if text.startswith(("+", "-")):
        text = text[1:]
    return text in {"inf", "infinity", "nan"}


def _numeric_literal(node):
    """The value of a numeric literal, or `None`. A sign is a `UnaryOp` over the literal in the IR, and
    `True`/`False` are not numbers here."""
    if isinstance(node, dict) and node.get("node_type") == "UnaryOp" and node.get("op") in {"neg", "pos"}:
        node = node.get("operand")
    if isinstance(node, dict) and node.get("node_type") == "Constant":
        value = node.get("value")
        if isinstance(value, (int, float)) and not isinstance(value, bool):
            return value
    return None


def _divides_by_nonzero_literal(right):
    """`n // 2`, `x % 10`, `t / 0.5`: a divisor that is a nonzero literal cannot raise
    `ZeroDivisionError`, so the operation stays on its total form."""
    value = _numeric_literal(right)
    return value is not None and value != 0


def _user_calls(node, names):
    """The module-scope functions in `names` that are called anywhere under `node`."""
    found = set()
    for sub in _walk_json_nodes(node):
        if sub.get("node_type") == "Call":
            func = sub.get("func")
            if isinstance(func, dict) and func.get("node_type") == "Name" and func.get("id") in names:
                found.add(func["id"])
    return found


#: Comparisons CPython evaluates for any two operands without raising. An ordering comparison or a
#: membership test raises `TypeError` for operands it cannot compare, such as a boxed `str` and a boxed
#: `int`, where the translation reads `False` (`PyAny.cmp` has no order for them).
_NON_RAISING_COMPARE_OPS = frozenset({"eq", "ne", "is", "isnot"})


def _cannot_raise(node):
    """Whether CPython evaluates `node` without raising, whatever its names hold: names, literals, a sign on a
    numeric literal, `not`, `and`, `or`, `==`, `!=`, `is`, `is not` and f-strings without a format spec or a
    conversion (`!r` and `!s` reach the IR as calls), built from such parts. A call, a subscript, an
    attribute, arithmetic and anything else could raise first."""
    if not isinstance(node, dict):
        return False
    kind = node.get("node_type")
    if kind in {"Name", "Constant"}:
        return True
    if kind == "UnaryOp":
        if node.get("op") == "not":
            return _cannot_raise(node.get("operand"))
        return _numeric_literal(node) is not None
    if kind == "Compare":
        return (node.get("op") in _NON_RAISING_COMPARE_OPS
                and _cannot_raise(node.get("left")) and _cannot_raise(node.get("right")))
    if kind in {"BoolOp", "JoinedStr"}:
        return all(_cannot_raise(part) for part in node.get("values") or [])
    if kind == "FormattedValue":
        return "format_spec" not in node and _cannot_raise(node.get("value"))
    return False


def _assert_parts_cannot_raise(stmt):
    """Whether an `assert`'s test and message evaluate without raising (see `_cannot_raise`). The scan does not
    look inside them, so only such an assert raises `AssertionError` and nothing else first."""
    msg = stmt.get("msg")
    return _cannot_raise(stmt.get("test")) and (msg is None or _cannot_raise(msg))


def _raising_unit_ok(fn):
    """Whether `annotate_raising_operations` may mark operations in `fn`. Decorated functions (memoized,
    properties, ...), generators, functions that define a function or a class inside themselves (closures
    that rebind outer variables included) and functions with contracts keep their total operations: each
    has its own lowering that a monadic body would break."""
    if fn.get("decorator_list"):
        return False
    for node in _walk_json_nodes(fn.get("body", []), skip_nested_function_bodies=True):
        kind = node.get("node_type")
        if kind in {"Yield", "YieldFrom", "Await", "Nonlocal", "FunctionDef", "AsyncFunctionDef", "ClassDef"}:
            return False
        if kind == "Call":
            func = node.get("func")
            if (isinstance(func, dict) and func.get("node_type") == "Name"
                    and func.get("id") in PASSTA_STAR_MEMBERS):
                return False
    return True


class _RaisingScan:
    """The operations one function body (or the `__main__` guard) lets the driver mark as raising.

    `block` walks the statements, and `expr` the expressions that code generation awaits in place: the
    value of an assignment or `return`, an expression statement, a condition, and what those hold
    through operators, comparisons, subscripts, f-strings and the arguments of calls that await their
    arguments. An operation anywhere else (a lambda, a comprehension, an `if` expression, an `and`/`or`
    operand, an attribute receiver, an index, a loop iterable) is not recorded: its consumer cannot
    await it, or lowers it in a way that does not.

    The same walk records which calls of module-scope functions sit where they are awaited. A function
    that starts to raise is awaited at every call, so one called anywhere else keeps its total operations."""

    def __init__(self, user_functions):
        self.user_functions = user_functions
        #: `(node, lexically inside a try body)` for each operation that has a raising form
        self.ops = []
        #: `id()` of each call of a module-scope function that code generation awaits in place
        self.awaited_calls = set()
        #: module-scope functions called somewhere inside a `try` body
        self.called_in_try = set()

    def block(self, stmts, in_try):
        for stmt in stmts or []:
            self.stmt(stmt, in_try)

    def stmt(self, stmt, in_try):
        if not isinstance(stmt, dict):
            return
        kind = stmt.get("node_type")
        if kind == "Try":
            self.called_in_try |= _user_calls(stmt.get("body"), self.user_functions)
            self.block(stmt.get("body"), True)
            # A handler, the `else` and the `finally` of a `try` are outside its handlers' reach.
            for handler in stmt.get("handlers") or []:
                if isinstance(handler, dict):
                    self.block(handler.get("body"), in_try)
            self.block(stmt.get("orelse"), in_try)
            self.block(stmt.get("finalbody"), in_try)
        elif kind in {"Assign", "AugAssign"}:
            target = stmt.get("target")
            if isinstance(target, dict) and target.get("node_type") in {"Name", "Subscript", "Attribute"}:
                if (kind == "AugAssign" and stmt.get("op") in _RAISING_AUGOPS
                        and not _divides_by_nonzero_literal(stmt.get("value"))):
                    self.ops.append((stmt, in_try))
                self.expr(stmt.get("value"), in_try)
        elif kind in {"Return", "Expr"}:
            self.expr(stmt.get("value"), in_try)
        elif kind == "Assert":
            # A failing assert throws `AssertionError` in the run twin. Its test and message are not
            # scanned (the prove twin lowers the test as a proposition, which cannot hold an await), so
            # only an assert whose test and message cannot raise first is marked. The run twin leaves any
            # other assert out, as it always did.
            if _assert_parts_cannot_raise(stmt):
                self.ops.append((stmt, in_try))
        elif kind in {"If", "While"}:
            self.expr(stmt.get("test"), in_try)
            self.block(stmt.get("body"), in_try)
            self.block(stmt.get("orelse"), in_try)
        elif kind == "For":
            self.block(stmt.get("body"), in_try)
            self.block(stmt.get("orelse"), in_try)
        elif kind == "With":
            self.block(stmt.get("body"), in_try)

    def expr(self, node, in_try):
        if not isinstance(node, dict):
            return
        kind = node.get("node_type")
        if kind == "BinOp":
            if (node.get("op") in _RAISING_BINOPS and not _is_string_format(node)
                    and not _divides_by_nonzero_literal(node.get("right"))):
                self.ops.append((node, in_try))
            self.expr(node.get("left"), in_try)
            self.expr(node.get("right"), in_try)
        elif kind == "UnaryOp":
            operand = node.get("operand")
            # `not x` on anything but a comparison goes through a truthiness conversion that the
            # awaiting lowering does not apply.
            if node.get("op") != "not" or (isinstance(operand, dict) and operand.get("node_type") == "Compare"):
                self.expr(operand, in_try)
        elif kind == "Compare":
            self.expr(node.get("left"), in_try)
            self.expr(node.get("right"), in_try)
        elif kind == "Call":
            self.call(node, in_try)
        elif kind == "Subscript":
            index = node.get("slice")
            # A slice clamps instead of raising, and a tuple index is a multi-dimensional read.
            if isinstance(index, dict) and index.get("node_type") not in {"Slice", "Tuple"}:
                self.ops.append((node, in_try))
            self.expr(node.get("value"), in_try)
        elif kind == "JoinedStr":
            for part in node.get("values") or []:
                self.expr(part, in_try)
        elif kind == "FormattedValue":
            self.expr(node.get("value"), in_try)

    def call(self, node, in_try):
        func = node.get("func")
        args = node.get("args") or []
        name = func.get("id") if isinstance(func, dict) and func.get("node_type") == "Name" else None
        # A call that unpacks `*args` has its own lowering, which does not await in place: nothing in
        # it is recorded, and a module-scope function called this way stays out of `awaited_calls`.
        if any(isinstance(arg, dict) and arg.get("node_type") == "Starred" for arg in args):
            return
        if name in self.user_functions:
            self.awaited_calls.add(id(node))
        # `int(7)` and `float(2.5)` cannot fail, so they keep their total form.
        if (name in _RAISING_CASTS and len(args) == 1 and not node.get("keywords")
                and _numeric_literal(args[0]) is None and not _is_non_finite_float_literal(node)):
            self.ops.append((node, in_try))
        awaits_arguments = (
            name in self.user_functions
            or name in _AWAITING_CALLEES
            or (isinstance(func, dict) and func.get("node_type") == "Attribute"
                and func.get("attr") in _AWAITING_METHODS)
        )
        if awaits_arguments:
            for arg in args:
                self.expr(arg, in_try)


def annotate_raising_operations(module_json):
    """Mark the partial operations that a `try` can observe raising: `x[i]` and `d[k]` (`IndexError`,
    `KeyError`), `a // b`, `a % b` and `a / b` (`ZeroDivisionError`), `int(s)` and `float(s)`
    (`ValueError`), `next(iter(xs))` (`StopIteration`) and an `assert` whose test and message cannot
    raise (`AssertionError`).

    The runtime evaluates each of these as a total function that returns a default where Python
    raises (the run twin leaves an `assert` out altogether), which keeps pure code pure
    and provable but means a handler never runs. An operation that sits in a `try` body, or in a
    function that a `try` body calls (directly or through other functions), gets `effect_mode:
    "except"` and `_raising_op: true`. The exception fixpoint that runs next then makes its function
    exception-effectful and every call to it awaited, and code generation emits the raising form of
    the operation. Operations that no handler can observe keep their total form, so a function with
    no `try` anywhere above it translates exactly as before.

    An operation is marked only where code generation awaits it in place (see `_RaisingScan`), and a
    function only if every call of it sits in such a place: a function whose calls or operations would
    land somewhere an await cannot go keeps its total form instead of failing to translate. A division
    by a nonzero literal and a cast of a numeric literal cannot fail, so they keep their total form too.
    A function that hands a mutated parameter back to its callers (see `annotate_threaded_params`) keeps
    its total form unless it raises already, and so does every function it calls.
    Class methods, top-level statements outside the `__main__` guard, decorated functions, generators,
    functions that define a function or a class inside themselves and functions with contracts are not
    touched."""
    if not (isinstance(module_json, dict) and module_json.get("node_type") == "Module"):
        return
    body = module_json.get("body", [])
    defs = [fn for fn in _collect_scope_function_defs(body) if isinstance(fn.get("name"), str)]
    copies = {}
    for fn in defs:
        copies[fn["name"]] = copies.get(fn["name"], 0) + 1
    functions = {
        fn["name"]: fn for fn in defs if copies[fn["name"]] == 1 and _raising_unit_ok(fn)
    }
    names = frozenset(functions)
    guards = [
        stmt for stmt in body
        if isinstance(stmt, dict) and stmt.get("node_type") == "If"
        and _is_main_guard_test(stmt.get("test"))
    ]

    scans = {}
    for name, fn in functions.items():
        scan = _RaisingScan(names)
        scan.block(fn.get("body"), False)
        scans[name] = scan
    guard_scans = []
    for guard in guards:
        scan = _RaisingScan(names)
        scan.block(guard.get("body"), False)
        guard_scans.append(scan)
    all_scans = list(scans.values()) + guard_scans

    # The observable region: functions a `try` body calls, and everything they call in turn.
    seeds = set()
    for scan in all_scans:
        seeds |= scan.called_in_try
    if not seeds and not any(in_try for scan in all_scans for _, in_try in scan.ops):
        return
    calls = {name: _user_calls(fn.get("body"), names) for name, fn in functions.items()}
    region = set()
    todo = list(seeds)
    while todo:
        name = todo.pop()
        if name not in region:
            region.add(name)
            todo.extend(calls[name])

    active = {}
    for name, scan in scans.items():
        ops = [node for node, in_try in scan.ops if in_try or name in region]
        if ops:
            active[name] = ops
    guard_ops = [node for scan in guard_scans for node, in_try in scan.ops if in_try]

    # Every call of a module-scope function that code generation does not await in place, and every
    # use of one as a value (`map(f, xs)`, a decorator), would break if that function started to raise.
    awaited = set()
    for scan in all_scans:
        awaited |= scan.awaited_calls
    callee_ids = set()
    awkward = set()
    for node in _walk_json_nodes(module_json):
        if node.get("node_type") == "Call":
            func = node.get("func")
            if isinstance(func, dict) and func.get("node_type") == "Name":
                callee_ids.add(id(func))
                if func.get("id") in names and id(node) not in awaited:
                    awkward.add(func["id"])
    for node in _walk_json_nodes(module_json):
        if (node.get("node_type") == "Name" and node.get("id") in names
                and id(node) not in callee_ids):
            awkward.add(node["id"])
    # A function that hands a mutated parameter back returns a tuple: it must not start to raise here.
    awkward |= {name for name, fn in functions.items() if fn.get("_threaded_params")}

    # A function that gets an operation to mark, and every function that calls it, becomes
    # exception-effectful. Drop the operations of any function whose effect would reach an awkward call.
    callers = {name: set() for name in functions}
    for caller, called in calls.items():
        for callee in called:
            callers[callee].add(caller)

    def upward(seed):
        reached = set(seed)
        pending = list(seed)
        while pending:
            for caller in callers[pending.pop()]:
                if caller not in reached:
                    reached.add(caller)
                    pending.append(caller)
        return reached

    direct = {
        name for name, fn in functions.items()
        if _body_has_direct_exception_syntax(fn.get("body", []))
    }
    already = upward(direct)
    marked = set(active)
    while True:
        bad = (upward(direct | marked) - already) & awkward
        if not bad:
            break
        marked = {name for name in marked if not (upward({name}) & bad)}

    for name in marked:
        for node in active[name]:
            node["effect_mode"] = "except"
            node["_raising_op"] = True
    for node in guard_ops:
        node["effect_mode"] = "except"
        node["_raising_op"] = True


def annotate_exception_effects(module_json):
    """Mark function defs and direct calls that require translated `Except` handling."""
    def annotate_scope(body):
        local_functions = {
            fn["name"]: fn
            for fn in _collect_scope_function_defs(body)
            if isinstance(fn.get("name"), str)
        }
        for fn in local_functions.values():
            annotate_scope(fn.get("body", []))

        effectful = {
            name: _body_has_direct_exception_syntax(fn.get("body", []))
            for name, fn in local_functions.items()
        }
        changed = True
        while changed:
            changed = False
            for name, fn in local_functions.items():
                if effectful[name]:
                    continue
                called = _body_calls_known_functions(fn.get("body", []), local_functions.keys())
                if any(effectful.get(callee, False) for callee in called):
                    effectful[name] = True
                    changed = True

        effectful_names = {name for name, is_effectful in effectful.items() if is_effectful}
        for name, fn in local_functions.items():
            if effectful[name]:
                fn["effect_mode"] = "except"
            _annotate_calls(fn.get("body", []), effectful_names)

        _annotate_calls(body, effectful_names)

    if isinstance(module_json, dict) and module_json.get("node_type") == "Module":
        annotate_scope(module_json.get("body", []))


def annotate_class_exception_effects(module_json):
    """Constructors and methods that raise, directly or through a call that does, are exception-effectful
    exactly like functions: mark them `effect_mode: "except"`, and every call reaching one. Runs after
    `_stamp_class_dispatch`, whose `_class_ctor`/`_receiver_class`/`_static_class` hints resolve calls."""
    body = module_json.get("body", []) if isinstance(module_json, dict) else []
    classes = [s for s in body if isinstance(s, dict) and s.get("node_type") == "ClassDef"]
    if not classes:
        return
    methods = {(c["name"], m.get("name")): m for c in classes for m in c.get("methods", [])}
    functions = {fn["name"]: fn for fn in _collect_scope_function_defs(body) if isinstance(fn.get("name"), str)}

    def raises(fn):
        return fn.get("effect_mode") == "except"

    def does_io(fn):
        return fn.get("effect_mode") == "io"

    def callee(call):
        func = call.get("func") or {}
        ctor = call.get("_class_ctor")
        if ctor is not None:
            return methods.get((ctor, "__init__"))
        cls = call.get("_receiver_class") or call.get("_static_class")
        if cls is not None and func.get("node_type") == "Attribute":
            return methods.get((cls, func.get("attr")))
        if func.get("node_type") == "Name":
            return functions.get(func.get("id"))
        return None

    def reaches_effect(call):
        target = callee(call)
        return target is not None and raises(target)

    for m in methods.values():
        if _body_has_direct_exception_syntax(m.get("body", [])):
            m["effect_mode"] = "except"
    changed = True
    while changed:
        changed = False
        for node in _walk_json_nodes(body):
            if _node_type(node) == "Call" and node.get("effect_mode") != "except" and reaches_effect(node):
                node["effect_mode"] = "except"
                changed = True
            elif _node_type(node) == "Call" and node.get("effect_mode") is None:
                target = callee(node)
                if target is not None and does_io(target):
                    node["effect_mode"] = "io"
                    changed = True
        # A method reaching IO (`date.today()` reads the clock) is IO-effectful, unless it raises.
        for m in methods.values():
            if m.get("effect_mode") is None and any(
                    n.get("effect_mode") == "io" and _node_type(n) != "FunctionDef"
                    for st in m.get("body", []) for n in _walk_json_nodes(st, skip_nested_function_bodies=True)):
                m["effect_mode"] = "io"
                changed = True
        for fn in list(methods.values()) + list(functions.values()):
            if raises(fn):
                continue
            if any(n.get("effect_mode") == "except" and _node_type(n) != "FunctionDef"
                   for st in fn.get("body", []) for n in _walk_json_nodes(st, skip_nested_function_bodies=True)):
                fn["effect_mode"] = "except"
                changed = True


def annotate_io_effects(module_json):
    """Mark input/print-bearing function defs and direct calls that require translated `IO` handling."""
    def annotate_scope(body):
        local_functions = {
            fn["name"]: fn
            for fn in _collect_scope_function_defs(body)
            if isinstance(fn.get("name"), str)
        }
        for fn in local_functions.values():
            annotate_scope(fn.get("body", []))

        io_effectful = {
            name: _body_has_direct_io_syntax(fn.get("body", []))
            for name, fn in local_functions.items()
            if fn.get("effect_mode") != "except"
        }
        changed = True
        while changed:
            changed = False
            for name, fn in local_functions.items():
                if fn.get("effect_mode") == "except":
                    continue
                if io_effectful.get(name, False):
                    continue
                called = _body_calls_known_functions(fn.get("body", []), local_functions.keys())
                if any(io_effectful.get(callee, False) for callee in called):
                    io_effectful[name] = True
                    changed = True

        io_effectful_names = {name for name, is_effectful in io_effectful.items() if is_effectful}
        for name, fn in local_functions.items():
            if fn.get("effect_mode") == "except":
                continue
            if io_effectful.get(name, False):
                fn["effect_mode"] = "io"
            _annotate_direct_io_calls(fn.get("body", []))
            _annotate_calls_with_mode(fn.get("body", []), io_effectful_names, "io")

        _annotate_direct_io_calls(body)
        _annotate_calls_with_mode(body, io_effectful_names, "io")

    if isinstance(module_json, dict) and module_json.get("node_type") == "Module":
        annotate_scope(module_json.get("body", []))


def _chain_root(node):
    """The root `Name` id of an attribute/subscript chain (`node.children[i]` -> "node")."""
    if not isinstance(node, dict):
        return None
    nt = node.get("node_type")
    if nt == "Name":
        return node.get("id")
    if nt in ("Attribute", "Subscript"):
        return _chain_root(node.get("value"))
    return None


def _chain_has_attr(node):
    """Whether a chain passes through >=1 `.attr` (so `node.next` counts, `node`/`arr[i]` do not)."""
    if not isinstance(node, dict):
        return False
    nt = node.get("node_type")
    if nt == "Attribute":
        return True
    if nt == "Subscript":
        return _chain_has_attr(node.get("value"))
    return False


def _module_needs_heap(node, advanced=None, mutated=None):
    """Best-effort whole-module detection that a program NEEDS reference (`--heap`) semantics: some
    cursor is BOTH advanced into its own field (`node = node.next` / `node = node.children[i]`) AND has
    that field mutated (`node.next = ...`, `node.children[i] = ...`, `node.cnt += ...`). Value semantics
    copies the cursor, so those writes are silently dropped — the trie / linked-list / tree pattern.
    Conservative: both signals must name the SAME cursor, so `arr[i] = v` or a read-only walk never
    trips it. Returns True iff the advanced-and-mutated cursor sets intersect."""
    top = advanced is None
    if top:
        advanced, mutated = set(), set()
    if isinstance(node, dict):
        nt = node.get("node_type")
        if nt == "Assign":
            tgt, val = node.get("target"), node.get("value")
            tname = tgt.get("id") if isinstance(tgt, dict) and tgt.get("node_type") == "Name" else None
            if tname is not None and _chain_root(val) == tname and _chain_has_attr(val):
                advanced.add(tname)          # cursor ADVANCE `node = node.attr...`
        if nt in ("Assign", "AugAssign"):
            tgt = node.get("target")
            # STRUCTURAL mutation `x.field[i] = ...` (container-element write through a cursor's field,
            # the trie `node.children[idx] = Trie()`). A plain scalar field write (`head.val = v`) is
            # deliberately excluded: value semantics returns a correct result for the linked-list walk
            # that does it, so flagging it would needlessly force the heap tier on a working program.
            if isinstance(tgt, dict) and tgt.get("node_type") == "Subscript" and _chain_has_attr(tgt.get("value")):
                r = _chain_root(tgt)
                if r is not None:
                    mutated.add(r)
        for value in node.values():
            _module_needs_heap(value, advanced, mutated)
    elif isinstance(node, list):
        for item in node:
            _module_needs_heap(item, advanced, mutated)
    if top:
        return bool(advanced & mutated)
    return False


def _node_has_direct_heap_syntax(node):
    """Whether `node` directly uses the heap (`--heap`): a class instantiation (`_class_ctor`), an
    instance-method call (`_receiver_class`), or a container literal. Does not descend into nested
    function bodies (they own their own effects)."""
    if isinstance(node, dict):
        if node.get("_class_ctor") is not None or node.get("_receiver_class") is not None:
            return True
        if node.get("node_type") in ("List", "Dict", "Set"):
            return True
        nt = node.get("node_type")
        for key, value in node.items():
            if nt == "FunctionDef" and key == "body":
                continue
            if _node_has_direct_heap_syntax(value):
                return True
    elif isinstance(node, list):
        return any(_node_has_direct_heap_syntax(item) for item in node)
    return False


def _annotate_heap_calls(node, heap_names):
    """Stamp `_heap_call` on every call to a heap-effectful user function, so codegen awaits it."""
    if isinstance(node, dict):
        if node.get("node_type") == "Call":
            func = node.get("func")
            if isinstance(func, dict) and func.get("node_type") == "Name" and func.get("id") in heap_names:
                node["_heap_call"] = True
        nt = node.get("node_type")
        for key, value in node.items():
            if nt == "FunctionDef" and key == "body":
                continue
            _annotate_heap_calls(value, heap_names)
    elif isinstance(node, list):
        for item in node:
            _annotate_heap_calls(item, heap_names)


def _function_own_bound_names(fn):
    """Names bound in `fn`'s OWN scope: its parameters plus every name assigned directly in its body.
    Does not descend into nested function bodies — those are separate scopes."""
    names = set(_function_arg_names(fn))
    for stmt in fn.get("body", []):
        for node in _walk_json_nodes(stmt, skip_nested_function_bodies=True):
            if isinstance(node, dict) and node.get("node_type") in {
                "Assign", "AnnAssign", "AugAssign", "For", "FunctionDef", "ClassDef",
            }:
                names |= _stmt_bound_names(node)
    return names


def _body_promotes_variable_cell(fn):
    """Whether `fn` promotes one of its locals to a shared `Ref` CELL under `--heap`: some nested
    closure REBINDS a captured local of `fn` (`nonlocal v; v = …`/`v += …`). Such a var is allocated
    as a cell in `fn`'s body, so `fn` is heap-effectful even with no direct heap syntax of its own —
    mirrors ClosureConvert's mutated-capture promotion. In-place container mutation (`v.append(…)`)
    needs no `nonlocal` and is already caught via the container-literal seed."""
    own_locals = _function_own_bound_names(fn)
    if not own_locals:
        return False
    for stmt in fn.get("body", []):
        for nested in _walk_json_nodes(stmt):
            if not (isinstance(nested, dict) and nested.get("node_type") == "FunctionDef"):
                continue
            nonlocal_names = set()
            for node in _walk_json_nodes(nested.get("body", []), skip_nested_function_bodies=True):
                if isinstance(node, dict) and node.get("node_type") == "Nonlocal":
                    nonlocal_names.update(n for n in node.get("names", []) if isinstance(n, str))
            # Guard against a bare `nonlocal v` (only read, never rebound): that stays a value param,
            # so flagging `fn` heap-effectful would make callers await a non-`HeapM` value.
            rebound = nonlocal_names & _function_own_bound_names(nested)
            if rebound & own_locals:
                return True
    return False


def _collect_module_class_names(module_json):
    """Every user-defined class name in the module (a param annotated with one is a heap object)."""
    names = set()
    for node in _walk_json_nodes(module_json):
        if isinstance(node, dict) and node.get("node_type") == "ClassDef":
            name = node.get("name")
            if isinstance(name, str):
                names.add(name)
    return names


def _function_has_ref_param(fn, class_names):
    """Under `--heap`, whether `fn` takes a parameter passed by `Ref` — a mutable container
    (`list`/`dict`/`set`) or a user object. Such a param makes `fn` heap-tier (its body derefs the
    ref) so its callers must await it. Reads the explicit `annotation` or the inferred `_ty`."""
    args = fn.get("args", {})
    if not isinstance(args, dict):
        return False
    for key in ("posonlyargs", "args", "kwonlyargs"):
        for arg in args.get(key, []):
            if not isinstance(arg, dict):
                continue
            for ann in (arg.get("annotation"), arg.get("_ty")):
                if _is_container_annotation(ann):
                    return True
                if (isinstance(ann, dict) and ann.get("node_type") == "Name"
                        and ann.get("id") in class_names):
                    return True
    return False


_CONTRACT_MARKERS = frozenset({"Requires", "Ensures", "Assume", "Assert", "Invariant", "Decreases"})


def _body_has_contract_call(fn):
    """Does the function's own body (not a nested def's) call a contract marker such as `Ensures`?"""
    for stmt in fn.get("body", []):
        for node in _walk_json_nodes(stmt, skip_nested_function_bodies=True):
            if _node_type(node) != "Call":
                continue
            func = node.get("func")
            if (isinstance(func, dict) and func.get("library_module") == "passta"
                    and func.get("library_member") in _CONTRACT_MARKERS):
                return True
    return False


def annotate_heap_effects(module_json):
    """Under `--heap`, mark calls to heap-effectful user functions with `_heap_call` (interprocedural
    fixpoint, mirroring `annotate_io_effects`): a function is heap-effectful if its body directly uses
    the heap, promotes a closure cell, takes a container/object (`Ref`) parameter, or (transitively)
    calls a heap-effectful function. Codegen then runs such functions in `HeapM` and awaits their calls."""
    class_names = _collect_module_class_names(module_json)
    def annotate_scope(body):
        local_functions = {
            fn["name"]: fn
            for fn in _collect_scope_function_defs(body)
            if isinstance(fn.get("name"), str)
        }
        for fn in local_functions.values():
            annotate_scope(fn.get("body", []))

        heap_effectful = {
            name: _node_has_direct_heap_syntax(fn.get("body", []))
            or _body_promotes_variable_cell(fn)
            or _function_has_ref_param(fn, class_names)
            for name, fn in local_functions.items()
        }
        changed = True
        while changed:
            changed = False
            for name, fn in local_functions.items():
                if heap_effectful.get(name, False):
                    continue
                called = _body_calls_known_functions(fn.get("body", []), local_functions.keys())
                if any(heap_effectful.get(callee, False) for callee in called):
                    heap_effectful[name] = True
                    changed = True

        heap_names = {name for name, is_effectful in heap_effectful.items() if is_effectful}
        for name in sorted(heap_names):
            if _body_has_contract_call(local_functions[name]):
                logger.warning(
                    "'%s' has a contract and runs on the heap (--heap): no theorem is generated for it, "
                    "and its Ensures clauses are not checked.", name)
        for fn in local_functions.values():
            _annotate_heap_calls(fn.get("body", []), heap_names)
        _annotate_heap_calls(body, heap_names)

    if isinstance(module_json, dict) and module_json.get("node_type") == "Module":
        annotate_scope(module_json.get("body", []))


def _annotate_container_return_calls(node, names):
    """Stamp `_returns_container` on each call (at this scope level) to a container-returning function."""
    if isinstance(node, dict):
        if node.get("node_type") == "Call":
            func = node.get("func")
            if isinstance(func, dict) and func.get("node_type") == "Name" and func.get("id") in names:
                node["_returns_container"] = True
        nt = node.get("node_type")
        for key, value in node.items():
            if nt == "FunctionDef" and key == "body":
                continue
            _annotate_container_return_calls(value, names)
    elif isinstance(node, list):
        for item in node:
            _annotate_container_return_calls(item, names)


def annotate_container_returning_calls(module_json):
    """Under `--heap`, stamp `_returns_container` on every call to a user function whose declared
    (`returns`) or inferred (`_ret_ty`) return type is a mutable container. The callee hands back the
    object-ref (`Ref (List …)`), so the caller must treat the result as a container-ref: a bound
    target is registered as a heap container (later `len`/subscript/iterate deref) and inline
    consumption dereferences the call result directly. Scope handling mirrors `annotate_heap_effects`.
    Runs AFTER type inference so unannotated container returns are caught via `_ret_ty`."""
    def _returns_container(fn):
        return _is_container_annotation(fn.get("returns")) or _is_container_annotation(fn.get("_ret_ty"))

    def annotate_scope(body):
        local_functions = {
            fn["name"]: fn
            for fn in _collect_scope_function_defs(body)
            if isinstance(fn.get("name"), str)
        }
        for fn in local_functions.values():
            annotate_scope(fn.get("body", []))
        container_returning = {name for name, fn in local_functions.items() if _returns_container(fn)}
        if not container_returning:
            return
        for fn in local_functions.values():
            _annotate_container_return_calls(fn.get("body", []), container_returning)
        _annotate_container_return_calls(body, container_returning)

    if isinstance(module_json, dict) and module_json.get("node_type") == "Module":
        annotate_scope(module_json.get("body", []))


# Library members whose result is a real (irrational) number — they lower to noncomputable `ℝ`
# in exact mode (mirrors `pythonLibraryMapReal?` on the Lean side). A function that (transitively)
# produces one of these can't stay in `ℚ`, so its floats lower to `ℝ` instead.
REAL_TRANSCENDENTAL_MEMBERS = {
    "math": {"sqrt", "exp", "log", "sin", "cos", "tan", "pi", "e"},
    "numpy": {"exp", "log", "log10", "log2", "sqrt", "std"},
    "scipy": {"pi", "gamma", "gmean", "norm"},
}


def _node_uses_transcendental(node):
    module = node.get("library_module")
    member = node.get("library_member")
    return (
        isinstance(module, str)
        and module in REAL_TRANSCENDENTAL_MEMBERS
        and member in REAL_TRANSCENDENTAL_MEMBERS[module]
    )


def _body_uses_transcendental(body):
    for stmt in body:
        for node in _walk_json_nodes(stmt, skip_nested_function_bodies=True):
            if isinstance(node, dict) and _node_uses_transcendental(node):
                return True
    return False


def _iter_function_defs(module_json):
    """Every `FunctionDef` node anywhere in the module (including class methods and nested defs)."""
    return [
        node
        for node in _walk_json_nodes(module_json)
        if isinstance(node, dict) and node.get("node_type") == "FunctionDef"
    ]


def _func_own_body_nodes(fn):
    """All IR nodes in `fn`'s OWN body — does not descend into nested function bodies."""
    for stmt in fn.get("body", []):
        yield from _walk_json_nodes(stmt, skip_nested_function_bodies=True)


def _callee_name(func):
    """The function/method name a `Call.func` refers to: a plain `Name` id, or an `Attribute`'s
    `attr` (so `self.sigmoid(x)` / `obj.m(x)` resolve to method `sigmoid`/`m` by name)."""
    if isinstance(func, dict):
        if func.get("node_type") == "Name":
            return func.get("id"), 0
        if func.get("node_type") == "Attribute":
            return func.get("attr"), 1  # method: args line up after the implicit `self`
    return None, 0


def _self_field_name(target):
    """If `target` writes to `self.<field>` (possibly through subscripts, e.g. `self.w[i] = …`),
    the field name; else `None`. Mutating an element makes the whole field hold the element type."""
    t = target
    while isinstance(t, dict) and t.get("node_type") == "Subscript":
        t = t.get("value")
    if isinstance(t, dict) and t.get("node_type") == "Attribute":
        owner = t.get("value")
        if isinstance(owner, dict) and owner.get("node_type") == "Name" and owner.get("id") == "self":
            return t.get("attr")
    return None


def _assign_base_name(node):
    """The root variable name an Assign/AnnAssign/AugAssign writes to, plus the `Name` target node
    when the target is a plain `Name`. Follows `Subscript`/`Attribute` chains to the root (so
    `w[0] = …` and `w[0][1] = …` both attribute to `w`), since mutating an element makes the whole
    container hold the element's type."""
    target = node.get("target")
    name_node = target if isinstance(target, dict) and target.get("node_type") == "Name" else None
    while isinstance(target, dict) and target.get("node_type") in ("Subscript", "Attribute"):
        target = target.get("value")
    if isinstance(target, dict) and target.get("node_type") == "Name":
        return target.get("id"), name_node
    return None, None


def annotate_real_flow(module_json):
    """Per-VARIABLE real-number dataflow. Marks (in exact mode) exactly the variables/parameters
    that hold an irrational `ℝ` value, so the Lean backend ascribes `ℝ` only to those slots and
    leaves everything else `ℚ`/`Int` (which stays computable + provable). Lean's `ℚ ↪ ℝ` scalar
    coercion bridges a `ℚ` value flowing into an `ℝ` scalar position (call args, `q + sqrt x`).

    Forward monotone fixpoint over a per-`(function, name)` lattice:
      - a variable assigned an expression that is real → real;
      - a call argument that is real → the callee's matching parameter is real (arg→param);
      - a function whose `return` value is real → "returns real", which makes `y = f(…)` real.
    An expression is real if it contains a transcendental member, references a real var/param, or
    calls a function that returns real.

    Stamps: `_real` on real parameter (`arg`) nodes and real assignment targets; `_real_fn` on any
    function/guard that produces or *handles* an `ℝ` (drives `noncomputable`, decoupled from which
    individual floats are `ℝ`)."""
    if not (isinstance(module_json, dict) and module_json.get("node_type") == "Module"):
        return

    functions = {}
    for fn in _iter_function_defs(module_json):
        name = fn.get("name")
        if isinstance(name, str):
            functions[name] = fn  # last def wins on a (rare) name collision

    param_names = {
        name: [
            a.get("arg")
            for a in fn.get("args", {}).get("args", [])
            if isinstance(a, dict)
        ]
        for name, fn in functions.items()
    }
    real_names = {name: set() for name in functions}  # real var/param names, per function
    returns_real = {name: False for name in functions}
    real_fields = set()  # instance fields `self.X` that hold an ℝ value (class-global)

    def expr_is_real(expr, scope):
        for node in _walk_json_nodes(expr, skip_nested_function_bodies=True):
            if not isinstance(node, dict):
                continue
            if _node_uses_transcendental(node):
                return True
            node_type = node.get("node_type")
            if node_type == "Name" and node.get("id") in real_names[scope]:
                return True
            if node_type == "Attribute":
                owner = node.get("value")
                if (
                    isinstance(owner, dict)
                    and owner.get("node_type") == "Name"
                    and owner.get("id") == "self"
                    and node.get("attr") in real_fields
                ):
                    return True
            if node_type == "Call":
                callee, _ = _callee_name(node.get("func"))
                if returns_real.get(callee, False):
                    return True
        return False

    changed = True
    while changed:
        changed = False
        for name, fn in functions.items():
            for node in _func_own_body_nodes(fn):
                node_type = node.get("node_type")
                if node_type in ("Assign", "AnnAssign", "AugAssign"):
                    base_name, _ = _assign_base_name(node)
                    value = node.get("value")
                    if (
                        base_name
                        and value is not None
                        and base_name not in real_names[name]
                        and expr_is_real(value, name)
                    ):
                        real_names[name].add(base_name)
                        changed = True
                    field = _self_field_name(node.get("target"))
                    if (
                        field
                        and field not in real_fields
                        and value is not None
                        and expr_is_real(value, name)
                    ):
                        real_fields.add(field)
                        changed = True
                elif node_type == "Call":
                    callee, self_offset = _callee_name(node.get("func"))
                    if callee in functions:
                        for i, arg in enumerate(node.get("args", [])):
                            pi = i + self_offset  # skip the implicit `self` for method calls
                            if pi >= len(param_names[callee]):
                                break
                            pname = param_names[callee][pi]
                            if (
                                pname
                                and pname not in real_names[callee]
                                and expr_is_real(arg, name)
                            ):
                                real_names[callee].add(pname)
                                changed = True
                    # A list-mutating method `xs.append(v)` / `.extend(v)` / `.insert(i, v)` makes
                    # the receiver hold `v`'s type — so a list built by appending real values is real.
                    func = node.get("func")
                    if (
                        isinstance(func, dict)
                        and func.get("node_type") == "Attribute"
                        and func.get("attr") in ("append", "extend", "insert")
                    ):
                        args = node.get("args", [])
                        if args and expr_is_real(args[-1], name):
                            recv = func.get("value")
                            if isinstance(recv, dict) and recv.get("node_type") == "Name":
                                rn = recv.get("id")
                                if rn and rn not in real_names[name]:
                                    real_names[name].add(rn)
                                    changed = True
                            else:
                                fld = _self_field_name(recv)
                                if fld and fld not in real_fields:
                                    real_fields.add(fld)
                                    changed = True
                elif node_type == "Return":
                    value = node.get("value")
                    if (
                        value is not None
                        and not returns_real[name]
                        and expr_is_real(value, name)
                    ):
                        returns_real[name] = True
                        changed = True

    # Stamp the IR with the converged marks.
    for name, fn in functions.items():
        reals = real_names[name]
        for a in fn.get("args", {}).get("args", []):
            if isinstance(a, dict) and a.get("arg") in reals:
                a["_real"] = True
        for node in _func_own_body_nodes(fn):
            node_type = node.get("node_type")
            if node_type in ("Assign", "AnnAssign", "AugAssign"):
                base_name, target_node = _assign_base_name(node)
                value = node.get("value")
                # Stamp EVERY assignment whose root var is real (even a `x = 0.0` whose own RHS
                # isn't real but `x` is real elsewhere), so the RHS is lowered in real-context
                # (literals → `ℝ`, list literals → `List ℝ`); the mutable then infers `ℝ`.
                # ALSO stamp when the RHS itself is real even if the target is not a single Name — a
                # TUPLE-unpack of a real-returning call (`dist, nn = find_nearest_neighbor(...)`): the
                # real-context makes each `float`-typed element `ℝ` (an `int` element is unaffected),
                # so an `ℝ` tuple slot is no longer mis-ascribed `ℚ` (there is no `Coe ℝ ℚ`).
                if (
                    base_name in reals
                    or _self_field_name(node.get("target")) in real_fields
                    or (value is not None and expr_is_real(value, name))
                ):
                    node["_real"] = True
                    if target_node is not None:
                        target_node["_real"] = True
            elif node_type == "Return" and returns_real[name]:
                # The function's return type is `ℝ`; lower every `return` value in real-context so a
                # literal-only branch (e.g. `return -1.0, []`) matches an `ℝ`-valued branch.
                node["_real"] = True

    # `_real_fn` (→ `noncomputable`) — a function is noncomputable if it produces or *handles* an ℝ
    # value, OR calls a `_real_fn` function (cascade through void calls too, e.g. `main` → `train`).
    real_fn = {
        name
        for name, fn in functions.items()
        if real_names[name]
        or returns_real[name]
        or any(expr_is_real(stmt, name) for stmt in fn.get("body", []))
    }
    changed = True
    while changed:
        changed = False
        for name, fn in functions.items():
            if name in real_fn:
                continue
            for node in _func_own_body_nodes(fn):
                if node.get("node_type") == "Call":
                    callee, _ = _callee_name(node.get("func"))
                    if callee in real_fn:
                        real_fn.add(name)
                        changed = True
                        break
    for name in real_fn:
        functions[name]["_real_fn"] = True

    # Stamp `_real` on the structure-field declarations of real instance fields (so the Lean
    # `structure` types them `ℝ`), matching the real-context values written into them.
    for node in _walk_json_nodes(module_json):
        if isinstance(node, dict) and node.get("node_type") == "ClassDef":
            for fld in node.get("fields", []):
                if isinstance(fld, dict) and fld.get("name") in real_fields:
                    fld["_real"] = True

    # The `__main__` guard becomes Lean's `def main`; if it calls a noncomputable (`_real_fn`)
    # function, that wrapper must be `noncomputable` too.
    real_fn_names = {name for name, fn in functions.items() if fn.get("_real_fn")}
    for stmt in module_json.get("body", []):
        if isinstance(stmt, dict) and stmt.get("node_type") == "If":
            guard_body = stmt.get("body", [])
            if _body_uses_transcendental(guard_body) or _body_calls_known_functions(
                guard_body, real_fn_names
            ):
                stmt["_real_fn"] = True


def _imported_alias_name(alias_node):
    asname = alias_node.get("asname")
    if isinstance(asname, str) and asname:
        return asname
    name = alias_node.get("name")
    if not isinstance(name, str) or not name:
        return None
    return name.split(".")[0]


def _stmt_bound_names(node):
    bound = set()
    if not isinstance(node, dict):
        return bound
    node_type = node.get("node_type")
    if node_type == "Name":
        ident = node.get("id")
        if isinstance(ident, str):
            bound.add(ident)
    elif node_type in {"Tuple", "List"}:
        for elt in node.get("elts", []):
            bound.update(_stmt_bound_names(elt))
    elif node_type == "arg":
        ident = node.get("arg")
        if isinstance(ident, str):
            bound.add(ident)
    elif node_type == "Assign":
        # The IR carries a single `target`; `targets` is tolerated for older/multi-target shapes.
        bound.update(_stmt_bound_names(node.get("target")))
        for target in node.get("targets", []):
            bound.update(_stmt_bound_names(target))
    elif node_type == "AnnAssign":
        bound.update(_stmt_bound_names(node.get("target")))
    elif node_type == "AugAssign":
        bound.update(_stmt_bound_names(node.get("target")))
    elif node_type == "For":
        bound.update(_stmt_bound_names(node.get("target")))
    elif node_type in {"FunctionDef", "ClassDef"}:
        name = node.get("name")
        if isinstance(name, str):
            bound.add(name)
    return bound


def _function_arg_names(fn_node):
    args = fn_node.get("args", {})
    names = set()
    if not isinstance(args, dict):
        return names
    for key in ("posonlyargs", "args", "kwonlyargs"):
        for arg in args.get(key, []):
            names.update(_stmt_bound_names(arg))
    names.update(_stmt_bound_names(args.get("vararg")))
    names.update(_stmt_bound_names(args.get("kwarg")))
    return names


def _comprehension_target_names(node):
    """Names bound by a comprehension/lambda target (`Name`, or the elements of a tuple/list target)."""
    names = set()
    def walk(n):
        if not isinstance(n, dict):
            return
        if n.get("node_type") == "Name":
            names.add(n.get("id"))
        elif n.get("node_type") in ("Tuple", "List"):
            for elt in n.get("elts", []) or []:
                walk(elt)
    walk(node)
    return names


def _annotate_library_refs_in_expr(node, import_env, shadowed=frozenset()):
    """`shadowed` are names bound LOCALLY (parameters, assignments, comprehension/lambda binders).
    They must not be read as library references even when they happen to share a name with a
    supported library — `def f(string)` makes `string.lower()` a method call, not `string.lower`."""
    if isinstance(node, list):
        for item in node:
            _annotate_library_refs_in_expr(item, import_env, shadowed)
        return
    if not isinstance(node, dict):
        return

    node_type = node.get("node_type")
    # A comprehension/lambda binder is a LOCAL name that SHADOWS any star-imported member of the same
    # name (`[e for e in xs]` / `lambda e: …` under `from math import *` must not rewrite `e` to the
    # math constant). Recurse into the sub-expression with those names removed from the import env.
    if node_type in ("ListComp", "SetComp", "DictComp", "GeneratorExp", "Lambda"):
        bound = set()
        if node_type == "Lambda":
            for arg in (node.get("args", {}) or {}).get("args", []) or []:
                if arg.get("arg"):
                    bound.add(arg.get("arg"))
        else:
            for gen in node.get("generators", []) or []:
                bound |= _comprehension_target_names(gen.get("target"))
        sub_env = {k: v for k, v in import_env.items() if k not in bound} if bound else import_env
        sub_shadowed = (shadowed | bound) if bound else shadowed
        for value in node.values():
            _annotate_library_refs_in_expr(value, sub_env, sub_shadowed)
        return

    if node_type == "Name":
        binding = import_env.get(node.get("id"))
        if binding and binding.get("kind") == "member":
            node["library_module"] = binding["module"]
            node["library_member"] = binding["member"]
    elif node_type == "Attribute":
        value = node.get("value")
        if isinstance(value, dict) and value.get("node_type") == "Name":
            vid = value.get("id")
            binding = import_env.get(vid)
            if binding and binding.get("kind") == "module":
                node["library_module"] = binding["module"]
                node["library_member"] = node.get("attr")
            elif vid in SUPPORTED_LIBRARY_IMPORTS and vid not in shadowed:
                # `bisect.bisect_left(...)`: a supported-library name used as `X.attr` is the MODULE,
                # even if `from bisect import *` also bound `bisect` (the function alias) — the attribute
                # access disambiguates to the module. Clear the receiver's stale member stamp so it is
                # not itself lowered as a library reference.
                node["library_module"] = vid
                node["library_member"] = node.get("attr")
                value.pop("library_module", None)
                value.pop("library_member", None)

    for key, value in node.items():
        if node_type == "FunctionDef" and key == "body":
            continue
        _annotate_library_refs_in_expr(value, import_env, shadowed)


def _library_star_members(root):
    """Public names `from <root> import *` brings into scope, taken from the Lean registry
    (`Libraries.libraryMembers`, served over `libraryInfo`) — every member the library maps or
    declares a `Behaviour` for. Reading the real CPython module instead would make the emitted Lean
    depend on which packages happen to be installed: numpy/scipy/pandas/sortedcontainers are not
    declared dependencies, so a star import of one bound NOTHING on a machine without them."""
    if root == "passta":
        return frozenset(PASSTA_STAR_MEMBERS)
    # `operator` re-exports many builtins (abs, pow, eq, …); `from operator import *` is in every
    # dataset preamble, so binding all of them would SHADOW those builtins corpus-wide. Bind only the
    # members the Lean registry actually maps (the operator-specific/arith/bitwise ones); everything
    # else falls through to its builtin (`abs`, `pow`, …).
    if root == "operator":
        return frozenset({"xor", "or_", "and_", "add", "sub", "mul", "mod", "floordiv"})
    # Python's `import *` skips underscore-prefixed names; a private member (`heapq._heapify_max`)
    # is still reachable qualified.
    exported = {m for m in _LIBRARY_MEMBERS.get(root, ()) if not m.startswith("_")}
    # The builtin `pow` is variadic: `pow(b, e, mod)` is modular exponentiation. A library `pow`
    # (e.g. `math.pow`, which is 2-arg and float-only) must never shadow it, or a 3-arg `pow(b, e, mod)`
    # mis-resolves to the 2-arg library function ("Function expected"). Let it fall through to builtin.
    return frozenset(exported) - {"pow"}


def _strip_library_annotation_from_binders(stmt):
    """Un-annotate the binder `Name`s of an assignment/loop target: a binder is a definition, not a
    reference. Without this, `inf = float('inf')` under `from math import *` emits
    `def Libraries.math.pyMathInf`. Loads inside a subscript target (`xs[gcd(a, b)] = v`) stay."""
    def strip(node):
        if not isinstance(node, dict):
            return
        node_type = node.get("node_type")
        if node_type == "Name":
            node.pop("library_module", None)
            node.pop("library_member", None)
        elif node_type in {"Tuple", "List"}:
            for elt in node.get("elts", []):
                strip(elt)

    if stmt.get("node_type") in {"Assign", "AnnAssign", "AugAssign", "For"}:
        strip(stmt.get("target"))
        for target in stmt.get("targets", []) or []:
            strip(target)


def _scope_bound_names(body):
    """Every name bound anywhere in a function body. A name assigned anywhere in a function is local
    for the whole body, so it can never refer to a star-imported member."""
    # `_stmt_bound_names` also yields the id of a bare `Name`, so restrict it to binding statements.
    binding_stmts = {"Assign", "AnnAssign", "AugAssign", "For", "FunctionDef", "ClassDef"}
    names = set()
    stack = list(body)
    while stack:
        node = stack.pop()
        if isinstance(node, dict):
            if node.get("node_type") in binding_stmts:
                names |= _stmt_bound_names(node)
            stack.extend(node.values())
        elif isinstance(node, list):
            stack.extend(node)
    return names


def _annotate_library_imports_in_scope(body, inherited_env=None, shadowed=frozenset()):
    env = dict(inherited_env or {})
    # Locally-bound names in THIS scope shadow same-named libraries for the whole scope (Python
    # binds per-function, not per-statement), so collect them up front.
    shadowed = set(shadowed) | set(_scope_bound_names(body))
    for stmt in body:
        if not isinstance(stmt, dict):
            continue
        node_type = stmt.get("node_type")
        if node_type == "Import":
            for alias_node in stmt.get("names", []):
                if not isinstance(alias_node, dict):
                    continue
                module_name = alias_node.get("name")
                local_name = _imported_alias_name(alias_node)
                root = _supported_library_root(module_name)
                # `import scipy.special as sp` / `import numpy as np`: bind the local name to the
                # top-level library so `sp.factorial` / `np.array` resolve through its registry.
                if root is not None and isinstance(local_name, str):
                    env[local_name] = {"kind": "module", "module": root}
            continue
        if node_type == "ImportFrom":
            module_name = stmt.get("module")
            root = _supported_library_root(module_name)
            if root is not None:
                is_submodule_path = isinstance(module_name, str) and "." in module_name
                for alias_node in stmt.get("names", []):
                    if not isinstance(alias_node, dict):
                        continue
                    member_name = alias_node.get("name")
                    local_name = _imported_alias_name(alias_node)
                    if member_name == "*":
                        # Bind every name the module exports; later local bindings shadow these.
                        for star_member in _library_star_members(root):
                            env[star_member] = {
                                "kind": "member",
                                "module": root,
                                "member": star_member,
                            }
                        continue
                    if isinstance(member_name, str) and isinstance(local_name, str):
                        # `from scipy import special` binds a submodule namespace; `from
                        # scipy.special import factorial` (and `from math import exp`) bind members.
                        if not is_submodule_path and member_name in LIBRARY_SUBMODULES.get(root, set()):
                            env[local_name] = {"kind": "module", "module": root}
                            continue
                        env[local_name] = {
                            "kind": "member",
                            "module": root,
                            "member": member_name,
                        }
            continue

        _annotate_library_refs_in_expr(stmt, env, shadowed)
        _strip_library_annotation_from_binders(stmt)

        # A binding here shadows a star-imported member from now on (`from math import *` then
        # `inf = float('inf')`). Annotate first, so the RHS still sees the old env.
        for bound_name in _stmt_bound_names(stmt):
            env.pop(bound_name, None)

        if node_type == "ClassDef":
            # Class methods are FunctionDefs under "methods"; annotate library refs in each body.
            for method in stmt.get("methods", []):
                if not isinstance(method, dict):
                    continue
                child_env = dict(env)
                for arg_name in _function_arg_names(method):
                    child_env.pop(arg_name, None)
                for local_name in _scope_bound_names(method.get("body", [])):
                    child_env.pop(local_name, None)
                _annotate_library_imports_in_scope(
                    method.get("body", []), child_env,
                    shadowed | set(_function_arg_names(method)))
        elif node_type == "FunctionDef":
            child_env = dict(env)
            for arg_name in _function_arg_names(stmt):
                child_env.pop(arg_name, None)
            for local_name in _scope_bound_names(stmt.get("body", [])):
                child_env.pop(local_name, None)
            _annotate_library_imports_in_scope(
                stmt.get("body", []), child_env,
                shadowed | set(_function_arg_names(stmt)))
        else:
            for body_key in ("body", "orelse", "finalbody"):
                nested = stmt.get(body_key)
                if isinstance(nested, list):
                    _annotate_library_imports_in_scope(nested, dict(env), shadowed)
            for handler in stmt.get("handlers", []):
                if isinstance(handler, dict):
                    _annotate_library_imports_in_scope(handler.get("body", []), dict(env), shadowed)
            for case in stmt.get("cases", []):
                if isinstance(case, dict):
                    _annotate_library_imports_in_scope(case.get("body", []), dict(env), shadowed)

        for bound_name in _stmt_bound_names(stmt):
            env.pop(bound_name, None)


def annotate_library_imports(module_json):
    """Annotate names/attributes that come from imported libraries such as `math`."""
    if isinstance(module_json, dict) and module_json.get("node_type") == "Module":
        _annotate_library_imports_in_scope(module_json.get("body", []))


# Lean/Mathlib globals brought into scope by `open PastaLean`/`open Libraries`/Mathlib. A user
# top-level `def max(...)` lands in the root namespace alongside core's `max`, so every bare `max`
# call is "ambiguous identifier `max`: [Max.max, max]". We rename such user functions (and their
# references) to a name containing `'` (invalid in Python, so it can never collide with a user name).
_RESERVED_LEAN_GLOBALS = frozenset({"max", "min", "insert", "id", "pred", "succ"})

# Builtins that a same-named user `def`/`class` must not be lowered as. Dunders are skipped, and so are
# exception classes, whose names raise/except matching compares as strings.
_PY_BUILTIN_SHADOW_RENAMES = frozenset(
    n for n in vars(builtins)
    if not n.startswith("__")
    and not (isinstance(getattr(builtins, n), type) and issubclass(getattr(builtins, n), BaseException))
)

# Valid Python names that are reserved Lean tokens: a local `rec` would open a recursive `let`.
_LEAN_KEYWORD_LOCALS = frozenset({"rec"})

# Builtins that code generation calls by name (`len`, `set`); a definition of one is always renamed.
_GENERATED_BUILTIN_CALLS = frozenset({"len", "set"})


def _scope_binds_name(funcdef, name):
    """Does this function scope bind `name` locally (a param, or an assignment/for-target anywhere in
    its own body, not descending into nested defs)? If so, `name` inside refers to the local, not the
    module-level function, and must not be renamed."""
    args = funcdef.get("args") or {}
    for key in ("args", "posonlyargs", "kwonlyargs"):
        if any(a.get("arg") == name for a in args.get(key, []) or []):
            return True
    for va in ("vararg", "kwarg"):
        if (args.get(va) or {}).get("arg") == name:
            return True
    for sub in _walk_json_nodes(funcdef.get("body", []), skip_nested_function_bodies=True):
        if sub.get("node_type") == "Name" and sub.get("id") == name \
                and (sub.get("ctx") or {}).get("node_type") == "Store":
            return True
    return False


def _rename_name_refs(node, old, new):
    """Rename every `Name`/`arg` reference `old` -> `new`, but stop descending into a nested function
    scope that rebinds `old` locally (its `old` is a different variable)."""
    if isinstance(node, list):
        for x in node:
            _rename_name_refs(x, old, new)
        return
    if not isinstance(node, dict):
        return
    if node.get("node_type") in ("FunctionDef", "AsyncFunctionDef", "Lambda") and _scope_binds_name(node, old):
        return
    if node.get("node_type") == "Name" and node.get("id") == old:
        node["id"] = new
    for v in node.values():
        _rename_name_refs(v, old, new)


def rename_reserved_shadows(module_json):
    """Rename top-level defs and classes named like a Lean global, `rec` or a builtin in use."""
    if not (isinstance(module_json, dict) and module_json.get("node_type") == "Module"):
        return
    body = module_json.get("body", [])
    referenced = {
        n.get("id") for n in _walk_json_nodes(body) if n.get("node_type") == "Name"
    } | _GENERATED_BUILTIN_CALLS
    targets = {
        stmt["name"]: stmt for stmt in body
        if isinstance(stmt, dict)
        and stmt.get("node_type") in ("FunctionDef", "AsyncFunctionDef", "ClassDef")
        and (stmt.get("name") in _RESERVED_LEAN_GLOBALS or stmt.get("name") in _LEAN_KEYWORD_LOCALS
             or (stmt.get("name") in _PY_BUILTIN_SHADOW_RENAMES and stmt.get("name") in referenced))
    }
    for old in targets:
        new = f"{old}'usr"
        # A module-level `def max` makes `max` refer to it throughout the module (Python resolves the
        # name at call time), except inside a scope that locally rebinds it — `_rename_name_refs` skips
        # those. The def's own `name` is not a `Name` node, so rename it explicitly.
        targets[old]["name"] = new
        _rename_name_refs(body, old, new)


def _module_imports_name(nodes, name):
    """Does an `import` or `from ... import` in the module bind `name`?"""
    for node in nodes:
        if node.get("node_type") not in ("Import", "ImportFrom"):
            continue
        for alias in node.get("names") or []:
            if isinstance(alias, dict):
                bound = alias.get("asname") or str(alias.get("name") or "").split(".")[0]
                if bound == name:
                    return True
    return False


def rename_lean_keyword_locals(module_json):
    """Rename a variable, parameter or nested function whose name is a Lean reserved token (`rec`) to
    `<name>'kw`, at every place the name is bound or read, so the generated `let` does not open a
    recursive let. Every spelling changes at once, so the program keeps its meaning; a `'` cannot occur
    in a Python identifier, so the new name cannot collide with a user name. Attribute, method and field
    names are a separate namespace and stay, and so does a name an import binds. A call that passes the
    renamed parameter by keyword is re-keyed when its callee is a function or class of the module."""
    if not (isinstance(module_json, dict) and module_json.get("node_type") == "Module"):
        return
    nodes = list(_walk_json_nodes(module_json))
    method_ids = {
        id(m) for n in nodes if n.get("node_type") == "ClassDef" for m in n.get("methods") or []
    }
    for old in sorted(_LEAN_KEYWORD_LOCALS):
        new = f"{old}'kw"
        if _module_imports_name(nodes, old):
            continue
        # Callees with a parameter named `old`: a keyword `old=` at a call of one of them names that
        # parameter. A class is called through its `__init__`, a method through an attribute.
        by_name, by_attr = set(), set()
        for n in nodes:
            node_type = n.get("node_type")
            if node_type == "ClassDef":
                for m in n.get("methods") or []:
                    if old in _function_arg_names(m):
                        if m.get("name") == "__init__":
                            by_name.add(n.get("name"))
                        else:
                            by_attr.add(m.get("name"))
            elif node_type in ("FunctionDef", "AsyncFunctionDef") and id(n) not in method_ids \
                    and old in _function_arg_names(n):
                by_name.add(n.get("name"))
        for n in nodes:
            node_type = n.get("node_type")
            if node_type == "Name" and n.get("id") == old:
                n["id"] = new
            elif node_type == "arg" and n.get("arg") == old:
                n["arg"] = new
            elif node_type in ("FunctionDef", "AsyncFunctionDef", "ClassDef") \
                    and n.get("name") == old and id(n) not in method_ids:
                n["name"] = new
            elif node_type == "ExceptHandler" and n.get("name") == old:
                n["name"] = new
            elif node_type in ("Global", "Nonlocal"):
                n["names"] = [new if x == old else x for x in n.get("names") or []]
            elif node_type in ("MatchAs", "MatchStar") and n.get("name") == old:
                n["name"] = new
            elif node_type == "MatchMapping" and n.get("rest") == old:
                n["rest"] = new
            elif node_type == "Call" and isinstance(n.get("keywords"), dict) and old in n["keywords"]:
                func = n.get("func") or {}
                if (func.get("node_type") == "Name" and func.get("id") in by_name) or (
                        func.get("node_type") == "Attribute" and func.get("attr") in by_attr):
                    n["keywords"] = {(new if k == old else k): v for k, v in n["keywords"].items()}


def _own_scope_nodes(scope):
    """The nodes of a function or lambda body, stopping at a nested function, lambda, class or
    comprehension: each of those is a scope of its own."""
    stack = [scope.get("body")]
    while stack:
        item = stack.pop()
        if isinstance(item, list):
            stack.extend(item)
        elif isinstance(item, dict):
            yield item
            if item.get("node_type") in ("FunctionDef", "AsyncFunctionDef", "Lambda", "ClassDef",
                                         "ListComp", "SetComp", "DictComp", "GeneratorExp"):
                continue
            stack.extend(item.values())


def _name_targets(target):
    """The `Name` nodes a binding target introduces: the name itself, or the names inside a tuple,
    list or starred target."""
    if not isinstance(target, dict):
        return []
    node_type = target.get("node_type")
    if node_type == "Name":
        return [target]
    if node_type in ("Tuple", "List"):
        return [name for elt in target.get("elts") or [] for name in _name_targets(elt)]
    if node_type == "Starred":
        return _name_targets(target.get("value"))
    return []


def annotate_user_bound_names(module_json):
    """Stamp a use of a builtin's name `_user_bound` when its scope binds it by plain assignment only."""
    if not (isinstance(module_json, dict) and module_json.get("node_type") == "Module"):
        return
    scopes = [n for n in _walk_json_nodes(module_json)
              if n.get("node_type") in ("FunctionDef", "AsyncFunctionDef", "Lambda")]
    for scope in scopes:
        own = list(_own_scope_nodes(scope))
        assigned, other, binders, declared = set(), set(), [], set()
        for n in own:
            node_type = n.get("node_type")
            if node_type in ("Assign", "AugAssign", "AnnAssign"):
                for target in [n.get("target")] + list(n.get("targets") or []):
                    for name_node in _name_targets(target):
                        assigned.add(name_node.get("id"))
                        binders.append(name_node)
            elif node_type in ("For", "NamedExpr"):
                other.update(name_node.get("id") for name_node in _name_targets(n.get("target")))
            elif node_type == "withitem":
                other.update(name_node.get("id") for name_node in _name_targets(n.get("optional_vars")))
            elif node_type == "Delete":
                for target in n.get("targets") or []:
                    other.update(name_node.get("id") for name_node in _name_targets(target))
            elif node_type in ("Import", "ImportFrom"):
                for alias in n.get("names") or []:
                    if isinstance(alias, dict):
                        other.add(alias.get("asname") or str(alias.get("name") or "").split(".")[0])
            elif node_type in ("ExceptHandler", "MatchAs", "MatchStar", "FunctionDef", "AsyncFunctionDef",
                               "ClassDef") and isinstance(n.get("name"), str):
                other.add(n["name"])
            elif node_type == "MatchMapping" and isinstance(n.get("rest"), str):
                other.add(n["rest"])
            elif node_type in ("Global", "Nonlocal"):
                declared.update(n.get("names") or [])
        candidates = (assigned - other - declared - _function_arg_names(scope)) & _PY_BUILTIN_SHADOW_RENAMES
        if not candidates:
            continue
        binder_ids = {id(b) for b in binders}
        for n in own:
            if n.get("node_type") == "Name" and n.get("id") in candidates and id(n) not in binder_ids:
                n["_user_bound"] = True


def _erase_type_variables(ast_tree):
    """Drop module-level `T = TypeVar("T")` and read `T` in annotations as `Any`: a generic function is
    translated at the dynamic type, and TypeInfer narrows what its uses pin down."""
    def is_typevar_call(v):
        f = getattr(v, "func", None)
        return isinstance(v, ast.Call) and (getattr(f, "id", None) == "TypeVar" or getattr(f, "attr", None) == "TypeVar")
    tvars = set()
    kept = []
    for stmt in ast_tree.body:
        if (isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name)
                and is_typevar_call(stmt.value)):
            tvars.add(stmt.targets[0].id)
        else:
            kept.append(stmt)
    if not tvars:
        return
    ast_tree.body = kept or [ast.Pass()]

    class _Erase(ast.NodeTransformer):
        def visit_Name(self, node):
            return ast.copy_location(ast.Name("Any", node.ctx), node) if node.id in tvars else node

        def visit_Constant(self, node):   # a string forward reference `"T"`
            return ast.copy_location(ast.Name("Any", ast.Load()), node) if node.value in tvars else node

    erase = _Erase()
    for n in ast.walk(ast_tree):
        if isinstance(n, ast.arg) and n.annotation is not None:
            n.annotation = erase.visit(n.annotation)
        elif isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.returns is not None:
            n.returns = erase.visit(n.returns)
        elif isinstance(n, ast.AnnAssign):
            n.annotation = erase.visit(n.annotation)


TYPING_HEADS = {"Union", "Optional", "Dict", "List", "Tuple", "Set", "FrozenSet", "Callable", "Sequence", "Mapping",
                "Iterable", "Iterator", "Any", "dict", "list", "tuple", "set", "frozenset", "int", "float", "str", "bool"}


def _inline_type_aliases(ast_tree):
    """Module-level type aliases (`Columns = Union[List[int], List[str]]`, `Df = Dict[str, Columns]`) are
    inlined into the annotations that name them and dropped: they are types, not values."""
    def is_typing_expr(v, known):
        if isinstance(v, ast.Name):
            return v.id in TYPING_HEADS or v.id in known
        if isinstance(v, ast.Attribute):          # `typing.List[...]`
            return v.attr in TYPING_HEADS
        if isinstance(v, ast.Subscript):
            return is_typing_expr(v.value, known)
        return False
    aliases: dict[str, ast.expr] = {}
    kept = []
    for stmt in ast_tree.body:
        if (isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name)
                and isinstance(stmt.value, (ast.Subscript, ast.Attribute)) and is_typing_expr(stmt.value, aliases)):
            aliases[stmt.targets[0].id] = stmt.value
        else:
            kept.append(stmt)
    if not aliases:
        return
    ast_tree.body = kept or [ast.Pass()]

    class _Inline(ast.NodeTransformer):
        def visit_Name(self, node):
            if node.id in aliases:
                return self.visit(copy.deepcopy(aliases[node.id]))
            return node

        def visit_Constant(self, node):   # a string forward reference to an alias
            if isinstance(node.value, str) and node.value in aliases:
                return self.visit(copy.deepcopy(aliases[node.value]))
            return node

    inline = _Inline()
    for n in ast.walk(ast_tree):
        if isinstance(n, ast.arg) and n.annotation is not None:
            n.annotation = inline.visit(n.annotation)
        elif isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.returns is not None:
            n.returns = inline.visit(n.returns)
        elif isinstance(n, ast.AnnAssign):
            n.annotation = inline.visit(n.annotation)


def _rewrite_next_iter(ast_tree):
    """`next(iter(e))` / `next(iter(e), d)`: the first element of `e` (`__pl_first`), the one iterator idiom
    that needs no iterator state; other uses of `next`/`iter` are left as they are."""
    class _First(ast.NodeTransformer):
        def visit_Call(self, node):
            self.generic_visit(node)
            if (isinstance(node.func, ast.Name) and node.func.id == "next" and node.args
                    and isinstance(node.args[0], ast.Call) and isinstance(node.args[0].func, ast.Name)
                    and node.args[0].func.id == "iter" and len(node.args[0].args) == 1 and len(node.args) <= 2):
                name = "__pl_first" if len(node.args) == 1 else "__pl_first_or"
                return ast.copy_location(ast.Call(ast.Name(name, ast.Load()), [node.args[0].args[0], *node.args[1:]], []), node)
            return node
    _First().visit(ast_tree)


def _own_nodes(fn):
    """The nodes of `fn`'s body outside nested definitions."""
    todo = list(fn.body)
    while todo:
        n = todo.pop()
        yield n
        if not isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda, ast.ClassDef)):
            todo.extend(ast.iter_child_nodes(n))


def _none_for_valueless_returns(ast_tree):
    """`-> None` for a function no `return` gives a value: whatever its annotation says, it returns `None`
    (an assertion helper `def check(x) -> bool: assert …`). Stubs (`pass`, `...`, a lone `raise`: abstract
    methods keep their declared type), generators and `NoReturn`/`Never` are left alone."""
    for fn in ast.walk(ast_tree):
        if not isinstance(fn, ast.FunctionDef) or fn.returns is None:
            continue
        if isinstance(fn.returns, ast.Constant) and fn.returns.value is None:
            continue
        if any(isinstance(n, ast.Name) and n.id in ("NoReturn", "Never") or
               isinstance(n, ast.Attribute) and n.attr in ("NoReturn", "Never") for n in ast.walk(fn.returns)):
            continue
        if all(isinstance(s, (ast.Pass, ast.Raise)) or isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant)
               for s in fn.body):
            continue
        own = list(_own_nodes(fn))
        if any(isinstance(n, (ast.Yield, ast.YieldFrom)) or
               isinstance(n, ast.Return) and n.value is not None and
               not (isinstance(n.value, ast.Constant) and n.value.value is None) for n in own):
            continue
        fn.returns = ast.copy_location(ast.Constant(None), fn.returns)


def _mark_called_functions(ast_tree):
    """Flag (`_pl_called`) each top-level function the rest of the module refers to (see
    `pysyntax.called_functions`)."""
    called = called_functions(ast_tree)
    for fn in ast_tree.body:
        if isinstance(fn, ast.FunctionDef):
            fn._pl_called = fn.name in called


def _sanitize_hole_identifiers(ast_tree):
    """Rename Python variables whose name is a single underscore when they are *read*.

    Python allows `_` as an ordinary identifier (e.g. `for _ in xs: a = int(_)`), but Lean
    treats a bare `_` as a placeholder/hole, so a read of it elaborates to a metavariable
    rather than the bound value. When `_` is only ever a throwaway binder (`for _ in range(n)`,
    `fun _ => ...`) emitting `_` is correct and idiomatic, so we leave those alone and only
    rewrite when `_` actually appears in a load position somewhere in the module.
    """
    reads_underscore = any(
        isinstance(n, ast.Name) and n.id == "_" and isinstance(n.ctx, ast.Load)
        for n in ast.walk(ast_tree)
    )
    if not reads_underscore:
        return
    safe = "__py_us"
    for n in ast.walk(ast_tree):
        if isinstance(n, ast.Name) and n.id == "_":
            n.id = safe
        elif isinstance(n, ast.arg) and n.arg == "_":
            n.arg = safe


def _local_module_file(root, dotted):
    """Resolve a dotted module name to a local file within `root`: a plain `.py`, a package
    `__init__.py`, or the longest prefix that is a module (the tail being a member). Returns the
    `Path` or None."""
    parts = dotted.split(".")
    p = root.joinpath(*parts)
    if p.with_suffix(".py").is_file():
        return p.with_suffix(".py")
    if (p / "__init__.py").is_file():
        return p / "__init__.py"
    for k in range(len(parts) - 1, 0, -1):
        q = root.joinpath(*parts[:k])
        if q.with_suffix(".py").is_file():
            return q.with_suffix(".py")
        if (q / "__init__.py").is_file():
            return q / "__init__.py"
    return None


def _statement_binding_names(node):
    """Names that one statement of a module body binds directly by `def`, `class` or assignment."""
    names = []

    def add_target(target):
        if isinstance(target, ast.Name):
            names.append(target.id)
        elif isinstance(target, (ast.Tuple, ast.List)):
            for elt in target.elts:
                add_target(elt)
        elif isinstance(target, ast.Starred):
            add_target(target.value)

    if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
        names.append(node.name)
    elif isinstance(node, ast.Assign):
        for target in node.targets:
            add_target(target)
    elif isinstance(node, ast.AnnAssign) and node.value is not None:
        add_target(node.target)
    return names


def _toplevel_binding_names(tree):
    """Names that a module body binds directly by `def`, `class` or assignment, in source order."""
    return [name for node in tree.body for name in _statement_binding_names(node)]


def _eager_reads(node):
    """Names that a module-level statement reads while it runs. The bodies of the functions and lambdas it
    defines run later, and annotations are types, so neither counts; the target of `x += 1` does."""
    reads = set()
    todo = [node]
    while todo:
        n = todo.pop()
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)):
            todo.extend(n.decorator_list)
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
            todo.extend(d for d in n.args.defaults + n.args.kw_defaults if d is not None)
            continue
        if isinstance(n, ast.AnnAssign):
            todo.extend(x for x in (n.target, n.value) if x is not None)
            continue
        if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load):
            reads.add(n.id)
        elif isinstance(n, ast.AugAssign) and isinstance(n.target, ast.Name):
            reads.add(n.target.id)
        todo.extend(ast.iter_child_nodes(n))
    return reads


def _late_bound_names(tree):
    """Top-level names of a module that are not renamed as its own: its module-level code reads the name at or
    above the statement that first binds it, while the name still means a builtin or an imported name, or an
    import binds the name again after that statement."""
    bound, late, reads = set(), set(), set()
    for node in tree.body:
        reads |= _eager_reads(node)
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            for a in node.names:
                name = a.asname or a.name.split(".")[0]
                if a.name != "*" and name in bound:
                    late.add(name)
            continue
        for name in _statement_binding_names(node):
            if name not in bound:
                bound.add(name)
                if name in reads:
                    late.add(name)
    return late


def _param_names(args):
    """The names of every parameter in an `ast.arguments`."""
    params = args.posonlyargs + args.args + args.kwonlyargs
    params += [p for p in (args.vararg, args.kwarg) if p is not None]
    return {p.arg for p in params}


def _scope_binders(body, stores=False, imports=True):
    """Names that one scope binds where the binder is a string, not a `Name` node, so a rename of the
    reads would leave the binder behind: nested def and class names, `except ... as` aliases, import
    aliases and match captures. `stores` adds every `Name` that is assigned or deleted, which is what a
    class body defines. Nested defs, classes, lambdas and comprehensions are separate scopes and are not
    entered. With `imports` false, import aliases are left out."""
    names = set()
    todo = list(body)
    while todo:
        node = todo.pop()
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            names.add(node.name)
            continue
        if isinstance(node, (ast.Lambda, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
            continue
        if isinstance(node, (ast.ExceptHandler, ast.MatchAs, ast.MatchStar)) and node.name:
            names.add(node.name)
        elif isinstance(node, ast.MatchMapping) and node.rest:
            names.add(node.rest)
        elif imports and isinstance(node, (ast.Import, ast.ImportFrom)):
            names.update(a.asname or a.name.split(".")[0] for a in node.names)
        elif stores and isinstance(node, ast.Name) and isinstance(node.ctx, (ast.Store, ast.Del)):
            names.add(node.id)
        todo.extend(ast.iter_child_nodes(node))
    return names


def _scope_imports(body):
    """The `import` statements of one function body in source order, in nested blocks too but not in nested
    defs and classes, which are scopes of their own."""
    found = []
    todo = list(reversed(body))
    while todo:
        node = todo.pop()
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            found.append(node)
        elif not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            todo.extend(reversed(list(ast.iter_child_nodes(node))))
    return found


def _module_stores(tree):
    """Names that a module body binds in its own namespace, in nested blocks too, other than by a top-level import."""
    return _scope_binders([s for s in tree.body if not isinstance(s, (ast.Import, ast.ImportFrom))], stores=True)


def _import_copy(name, target, node):
    """`name = target` where the import `node` stands: a file's own global for an imported constant."""
    assign = ast.Assign(targets=[ast.Name(id=name, ctx=ast.Store())], value=ast.Name(id=target, ctx=ast.Load()))
    return ast.copy_location(assign, node)


def _nonlocal_import_residue(node, root):
    """The part of an `import` or `from ... import` statement that does not name a local module, or None
    when all of it does. The inliner replaces local modules with their definitions and keeps the rest, so
    a library or contract import still binds its names in the flat program. A `from __future__` import is
    left out: it has to open its file, and the flat program starts with the inlined definitions."""
    if isinstance(node, ast.Import):
        names = [a for a in node.names if not _local_module_file(root, a.name)]
        if not names:
            return None
        if len(names) == len(node.names):
            return node
        return ast.copy_location(ast.Import(names=names), node)
    if (node.level == 0 and node.module and node.module != "__future__"
            and not _local_module_file(root, node.module)):
        return node
    return None


def _is_main_guard(node):
    """Whether `node` is `if __name__ == "__main__":`, in either operand order."""
    test = node.test if isinstance(node, ast.If) else None
    if not (isinstance(test, ast.Compare) and len(test.ops) == 1 and isinstance(test.ops[0], ast.Eq)):
        return False
    sides = [test.left, test.comparators[0]]
    return (sum(isinstance(s, ast.Name) and s.id == "__name__" for s in sides) == 1
            and sum(isinstance(s, ast.Constant) and s.value == "__main__" for s in sides) == 1)


def _literal_all(tree):
    """The strings of a module's `__all__ = [...]` (or a tuple) when every element is a string literal and
    nothing else touches `__all__`, else None."""
    for node in tree.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1:
            target = node.targets[0]
        elif isinstance(node, ast.AnnAssign):
            target = node.target
        else:
            continue
        value = node.value
        if (isinstance(target, ast.Name) and target.id == "__all__"
                and isinstance(value, (ast.List, ast.Tuple))
                and all(isinstance(e, ast.Constant) and isinstance(e.value, str) for e in value.elts)):
            mentions = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Name) and n.id == "__all__")
            return [e.value for e in value.elts] if mentions == 1 else None
    return None


def resolve_local_imports(source_code, module_dir, as_tree=False):
    """Inline a program's LOCAL imports so single-module inference sees the whole reachable program.

    PastaLean translates each file to its own Lean module, but the `TypeInfer` pass runs per-module,
    so a call to an imported function (`from helper import f; x = f()`) leaves `x` untyped. When the
    imported module is a LOCAL sibling `.py`/package (submodule, `__init__.py`, alias, dotted call —
    all present on disk next to the file), we resolve it here: the names that a reachable module binds
    by a top-level def, class or assignment are inlined under mangled names, in its own code as well.
    A name that its code reads before binding it, or imports again afterwards, keeps the builtin or
    imported meaning instead, and an imported constant that the module assigns again gets a mangled
    copy of its own. Qualified reads (`mod.f()`, `pkg.sub.f()`, `alias.f()`) are rewritten to the
    mangled names, producing one flat self-contained program. The `if __name__ == "__main__":` block
    of a module does not run.
    Library/foreign imports (numpy, random, …) are kept as they are, apart from `from __future__`
    imports. Returns the rewritten source, or None when nothing local resolves.

    `as_tree` returns the combined AST instead of unparsed source, so the main file's nodes keep
    their ORIGINAL `lineno` (unparsing renumbers everything). Inlined defs are marked `_pl_foreign`,
    since their line numbers belong to another file.
    """
    if not module_dir:
        return None
    # Fast path: a file with no `import` at all has nothing local to resolve, so skip the parse
    # entirely (this pass otherwise parses the source a second time on top of translate_to_json).
    if "import" not in source_code:
        return None
    root = Path(module_dir)
    try:
        main_tree = ast.parse(source_code)
    except SyntaxError:
        return None

    prepended, module_defs, loading, star_exports = [], {}, set(), {}
    # The renamed names that hold a module constant: assigned at top level, not a function or a class.
    constant_targets = set()

    def mangle(dotted, name):
        return "m_" + dotted.replace(".", "_") + "_" + name

    def rebound_constants(tree, binds, own):
        """The imported constants that a file assigns again and does not own, each with its import's target."""
        return {n: binds[n][1] for n in _module_stores(tree) if n not in own and n in binds
                and binds[n][0] == "name" and binds[n][1] in constant_targets}

    def resolve_binds(tree, cur_dotted, loader, origins):
        binds = {}
        # The names this file binds itself: by def, class or assignment, and by an import from a library.
        own_names = set(_toplevel_binding_names(tree))
        for node in tree.body:
            if isinstance(node, (ast.Import, ast.ImportFrom)):
                residue = _nonlocal_import_residue(node, root)
                if residue is not None:
                    own_names.update(a.asname or a.name.split(".")[0] for a in residue.names if a.name != "*")
        pkg = cur_dotted.rsplit(".", 1)[0] if "." in cur_dotted else ""
        for node in tree.body:
            if isinstance(node, ast.Import):
                for a in node.names:
                    if _local_module_file(root, a.name):
                        loader(a.name)
                        binds[a.asname or a.name.split(".")[0]] = ("mod", a.name if a.asname else a.name.split(".")[0])
            elif isinstance(node, ast.ImportFrom):
                mod = node.module or ""
                if node.level and pkg:
                    mod = pkg + ("." + mod if mod else "")
                mod_file = _local_module_file(root, mod) if mod else None
                members = loader(mod) if mod_file else {}
                for a in node.names:
                    if a.name == "*":
                        # The module's `__all__`, else its public names; not a name this file binds itself.
                        exported = star_exports.get(mod)
                        if exported is None:
                            exported = [n for n in members if not n.startswith("_")]
                        for n in exported:
                            if n in members and n not in own_names:
                                binds[n] = ("name", members[n])
                                origins[n] = node
                        continue
                    tgt = members.get(a.name)
                    sub = (mod + "." + a.name) if mod else a.name
                    sub_file = _local_module_file(root, sub)
                    if tgt:
                        binds[a.asname or a.name] = ("name", tgt)
                        origins[a.asname or a.name] = node
                    # `from pkg import submodule` — only when `pkg.submodule` is a DISTINCT file (not
                    # the same module reached via the prefix fallback, i.e. `name` is a member/const).
                    elif sub_file is not None and sub_file != mod_file:
                        loader(sub)
                        binds[a.asname or a.name] = ("mod", sub)
        return binds

    def load_module(dotted):
        if dotted in module_defs:
            return module_defs[dotted]
        if dotted in loading:
            return {}
        loading.add(dotted)
        f = _local_module_file(root, dotted)
        members = {}
        module_defs[dotted] = members
        if f is None:
            return members
        try:
            tree = ast.parse(f.read_text())
        except SyntaxError:
            return members
        exported = _literal_all(tree)
        if exported is not None:
            star_exports[dotted] = exported
        # The module's own names are renamed (but not late-bound ones) and are members before its imports load.
        late = _late_bound_names(tree)
        own = {n: ("name", mangle(dotted, n)) for n in _toplevel_binding_names(tree) if n not in late}
        members.update((n, b[1]) for n, b in own.items())
        constant_targets.update(own[n][1] for s in tree.body if isinstance(s, (ast.Assign, ast.AnnAssign))
                                for n in _statement_binding_names(s) if n in own)
        origins = {}
        binds = resolve_binds(tree, dotted, load_module, origins)
        # An imported constant that the module assigns again is a global of its own, copied at the import.
        copies = rebound_constants(tree, binds, own)
        own.update((n, ("name", mangle(dotted, n))) for n in copies)
        constant_targets.update(own[n][1] for n in copies)
        # What the module imported is part of its namespace as well, and its own names win over it.
        members.update((n, b[1]) for n, b in binds.items() if b[0] == "name" and n not in own)
        members.update((n, own[n][1]) for n in copies)
        binds.update(own)
        for node in tree.body:
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                new = mangle(dotted, node.name)
                members[node.name] = new
                node = _rewrite(node, binds, dotted)
                node.name = new
                prepended.append(node)
            elif isinstance(node, (ast.Import, ast.ImportFrom)):
                residue = _nonlocal_import_residue(node, root)
                if residue is not None:
                    prepended.append(residue)
                prepended.extend(_import_copy(own[n][1], t, node) for n, t in copies.items() if origins[n] is node)
            elif _is_main_guard(node):
                # An imported module has another `__name__`, so only the `else` branch of its guard runs.
                prepended.extend(_rewrite(stmt, binds, dotted) for stmt in node.orelse)
            else:
                prepended.append(_rewrite(node, binds, dotted))
        return members

    def _narrow(binds, names):
        """`binds` without the names that a nested scope binds itself."""
        drop = {n for n in names if n in binds}
        return {k: v for k, v in binds.items() if k not in drop} if drop else binds

    class _Rewriter(ast.NodeTransformer):
        def __init__(self, binds, scope_binds=None, own_stores=(), *, dotted):
            self.binds = binds
            # The module being rewritten, which an import inside one of its functions is resolved against.
            self.dotted = dotted
            # What a function nested here resolves its names against: a class body is not a scope for it.
            self.scope_binds = binds if scope_binds is None else scope_binds
            # The names that a class-body statement assigns: attributes of the class, which keep their names.
            self.own_stores = own_stores

        def _chain(self, node):
            parts = []
            while isinstance(node, ast.Attribute):
                parts.append(node.attr); node = node.value
            if isinstance(node, ast.Name):
                parts.append(node.id); return list(reversed(parts))
            return None

        def visit_Attribute(self, node):
            self.generic_visit(node)
            chain = self._chain(node)
            if not chain:
                return node
            head = self.binds.get(chain[0])
            if head is None or head[0] != "mod":
                return node
            modname = head[1]
            for seg in chain[1:-1]:
                modname = modname + "." + seg
            m = load_module(modname).get(chain[-1])
            # Only a read resolves: an assignment to `mod.NAME` would also change what importers of the name see.
            if m and isinstance(node.ctx, ast.Load):
                return ast.copy_location(ast.Name(id=m, ctx=node.ctx), node)
            return node

        def visit_Name(self, node):
            if node.id in self.own_stores and not isinstance(node.ctx, ast.Load):
                return node
            b = self.binds.get(node.id)
            return ast.copy_location(ast.Name(id=b[1], ctx=node.ctx), node) if b and b[0] == "name" else node

        def visit_MatchValue(self, node):
            # A dotted value pattern stays dotted: as a bare name it would read as a capture pattern.
            dotted_value = node.value
            self.generic_visit(node)
            if isinstance(dotted_value, ast.Attribute) and isinstance(node.value, ast.Name):
                node.value = dotted_value
            return node

        def _comprehension(self, node):
            # The variable of a comprehension is local to it, even when the class body assigns that name.
            outer, self.own_stores = self.own_stores, ()
            self.generic_visit(node)
            self.own_stores = outer
            return node

        visit_ListComp = visit_SetComp = visit_DictComp = visit_GeneratorExp = _comprehension

        def visit_Global(self, node):
            node.names = [self._renamed(n) for n in node.names]
            return node

        visit_Nonlocal = visit_Global

        def _renamed(self, name):
            b = self.binds.get(name)
            return b[1] if b and b[0] == "name" else name

        def visit_FunctionDef(self, node):
            # Decorators, annotations and defaults are evaluated in the enclosing scope, the body in a new one.
            body, node.body = node.body, []
            self.generic_visit(node)
            params = _param_names(node.args)
            binds = _narrow(self.scope_binds, params | _scope_binders(body))
            imports = _scope_imports(body)
            if imports:
                # A name bound only by the body's imports, all to one target, is resolved for the whole function.
                others = params | _scope_binders(body, imports=False)
                targets = {}
                for imp in imports:
                    made = resolve_binds(ast.Module(body=[imp], type_ignores=[]), self.dotted, load_module, {})
                    for name in _scope_binders([imp]):
                        targets.setdefault(name, set()).add(made.get(name))
                found = {n: next(iter(t)) for n, t in targets.items()
                         if len(t) == 1 and None not in t and n not in others}
                binds = {**binds, **found}
            inner = _Rewriter(binds, dotted=self.dotted)
            node.body = [inner.visit(stmt) for stmt in body]
            return node

        visit_AsyncFunctionDef = visit_FunctionDef

        def visit_Lambda(self, node):
            node.args = self.visit(node.args)
            inner = _Rewriter(_narrow(self.scope_binds, _param_names(node.args)), dotted=self.dotted)
            node.body = inner.visit(node.body)
            return node

        def visit_ClassDef(self, node):
            # A name that the body assigns is a class attribute and keeps its name, except in a read before it.
            body, node.body = node.body, []
            self.generic_visit(node)
            stored = set()
            for stmt in body:
                stores = _scope_binders([stmt], stores=True)
                # A simple statement reads before it assigns; a loop, branch, `with` or `try` may read it after.
                simple = isinstance(stmt, (ast.Assign, ast.AnnAssign, ast.AugAssign, ast.FunctionDef,
                                           ast.AsyncFunctionDef, ast.ClassDef))
                inner = _Rewriter(_narrow(self.scope_binds, stored if simple else stored | stores),
                                  self.scope_binds, own_stores=stores, dotted=self.dotted)
                node.body.append(inner.visit(stmt))
                # An annotation without a value declares a name and leaves it unassigned.
                if not (isinstance(stmt, ast.AnnAssign) and stmt.value is None):
                    stored |= stores
            return node

    def _rewrite(node, binds, dotted):
        return _Rewriter(binds, dotted=dotted).visit(node)

    main_origins = {}
    main_binds = resolve_binds(main_tree, "__main__", load_module, main_origins)
    if not main_binds:
        return None
    # The main file's names stay bare, so its own global for an imported constant it assigns again is bare.
    main_copies = rebound_constants(main_tree, main_binds, ())
    for name in main_copies:
        del main_binds[name]
    kept = []
    for n in main_tree.body:
        if isinstance(n, (ast.Import, ast.ImportFrom)):
            residue = _nonlocal_import_residue(n, root)
            if residue is not None:
                kept.append(residue)
            kept.extend(_import_copy(name, t, n) for name, t in main_copies.items() if main_origins[name] is n)
        else:
            kept.append(_rewrite(n, main_binds, "__main__"))
    main_tree.body = prepended + kept
    if as_tree:
        for top in prepended:
            for n in ast.walk(top):
                n._pl_foreign = True
        return ast.fix_missing_locations(main_tree)
    try:
        return ast.unparse(ast.fix_missing_locations(main_tree))
    except Exception:  # noqa: BLE001
        return None



def translate_to_json(source_code, filepath=None, best_effort=False, infer_only=False,
                      resolve_imports=True, raising_ops=True):
    """
    Parses Python source code and translates it to a JSON IR.
    If `filepath` is provided, it first runs the annotator code to add type annotations,
    else the source_code argument will be used as-is for translation.

    `infer_only` skips the codegen-only effect passes (exception/IO effects, real-flow, main-guard)
    for the `inferTypes` task, which reads none of them — a ~30% IR-build speedup for the benchmark.

    `raising_ops` lets the exception-effect pass mark the partial operations that a `try` can observe
    (`annotate_raising_operations`); `--heap` translation turns it off, since the heap monads have no
    raising forms of those operations yet.

    When `best_effort` is set, unsupported statements (foreign libraries, unhandled syntax) are
    replaced by `pyUnsupported(...)` placeholders instead of aborting; dropped lines are logged
    to stderr.
    """
    # Type annotation is no longer a Python pre-pass: the Lean `TypeInfer` engine infers and stamps
    # types on the IR (`inferTypes` task), so the source is parsed as-is. `filepath` is kept only to
    # resolve cross-file imports (`module_dir` below).
    # Inline LOCAL sibling imports so per-module inference sees the whole reachable program
    # (`from helper import f; x = f()` → `x` typed). Library/foreign imports are left untouched.
    # `resolve_imports=False` is the repo-level path: keep each file a separate module (imports left
    # in the IR) so the Lean `inferRepo` task does all cross-file resolution itself.
    # Under `infer_only` the combined program is taken as an AST, not as unparsed source, so the
    # checked file's own nodes keep their real line numbers for diagnostics.
    ast_tree = None
    if filepath and resolve_imports:
        _resolved = resolve_local_imports(source_code, str(Path(filepath).resolve().parent),
                                          as_tree=infer_only)
        if _resolved is not None:
            if infer_only:
                ast_tree = _resolved
            else:
                source_code = _resolved
    logger.debug("Source passed to Python AST parser:\n%s", source_code)
    if ast_tree is None:
        ast_tree = ast.parse(source_code)
    _sanitize_hole_identifiers(ast_tree)
    _erase_type_variables(ast_tree)
    _inline_type_aliases(ast_tree)
    _rewrite_next_iter(ast_tree)
    for _alias in resolve_call_only_aliases(ast_tree):
        logger.debug("call-only alias: %r replaced by its callee", _alias)
    for _cursor in rewrite_stateful_iterators(ast_tree):
        logger.debug("stateful iterator: %r rewritten as a cursor", _cursor)
    strip_contract_decorators(ast_tree)
    _none_for_valueless_returns(ast_tree)
    _mark_called_functions(ast_tree)
    if logger.isEnabledFor(logging.DEBUG):
        logger.debug("Parsed Python AST:\n%s", ast.dump(ast_tree, indent=4))
    module_dir = str(Path(filepath).resolve().parent) if filepath else None
    translator = ASTToJsonLeanVisitor(
        source_code,
        best_effort=best_effort,
        supported_modules=set(SUPPORTED_LIBRARY_IMPORTS) | set(LIBRARY_IMPORT_ALIASES),
        type_only_modules=TYPE_ONLY_IMPORTS,
        module_dir=module_dir,
        infer_only=infer_only,
    )
    data = translator.visit(ast_tree)
    # Record which statements best-effort degraded, so callers (`TranslationResult.unsupported`)
    # can report them instead of having to scrape the log.
    global _LAST_UNSUPPORTED
    _LAST_UNSUPPORTED = list(translator.unsupported_log)
    if best_effort and translator.unsupported_log:
        logger.warning(
            "best-effort: replaced %d unsupported statement(s) with pyUnsupported placeholders:",
            len(translator.unsupported_log),
        )
        for src in translator.unsupported_log:
            logger.warning("  unsupported: %s", src)
    rename_reserved_shadows(data)
    rename_lean_keyword_locals(data)
    annotate_library_imports(data)          # inference reads library_module/member
    annotate_threaded_params(data)          # a top-level mutator hands its parameter back
    if not infer_only:
        if raising_ops:
            annotate_raising_operations(data)   # seeds the exception fixpoint below
        annotate_exception_effects(data)    # codegen effects only — the inferTypes task ignores them
        annotate_io_effects(data)
        annotate_real_flow(data)
        annotate_main_entrypoint(data)
    annotate_toplevel_state(data)
    annotate_if_assigned_names(data)        # inference reads if_assigned_names (hoist ascription)
    if logger.isEnabledFor(logging.DEBUG):
        logger.debug("Generated JSON IR: %s", json.dumps(data))
    return json.dumps(data)

# Process-wide default backend, started lazily on first use. Callers that want an explicit
# lifetime (e.g. `Session`) build their own `LeanBackendClient` and pass it as `client=`.
_LEAN_BACKEND = LeanBackendClient(REPO_ROOT)
atexit.register(_LEAN_BACKEND.close)


def invoke_lean_backend(ast_json, target, check=True, client=None):
    """Send one JSON AST node to the Lean backend and return the parsed JSON response."""
    backend = client or _LEAN_BACKEND
    try:
        return backend.request(
            ast_json,
            target,
            check,
            numeric_mode=_NUMERIC_MODE,
            run_suffix=_RUN_SUFFIX,
            user_names=_USER_NAMES,
            best_effort=_BEST_EFFORT,
            heap=_HEAP_MODE,
            generic_element=_GENERIC_ELEMENT,
        )
    except Exception as err:
        return {"result": False, "error": str(err)}


def _splice_taste_winners(code, winners):
    """Replace each `taste?` proof obligation in `code` with its winning tactic, matched by *byte
    offset*: `winners` is a list of ``{"pos": <byte offset into code>, "proof": <tactic>}``. Matching
    by position (not append order) is essential — a `mvcgen … with taste?` whose VCs `mvcgen` itself
    discharged records NO winner, so order-based zipping would shift every later token onto the wrong
    proof. A token with a matching winner gets it (prettified); a `with taste?` with no winner is a
    self-closed `mvcgen` → drop the dead `with` clause; any other unmatched `taste?` → `sorry`.

    Comment/string aware: `taste?` ALSO shows up inside docstrings/comments (e.g. ``:= by taste?`` in
    prose), which aren't elaborated and have no winner. Those never match a `pos`, so they're left
    untouched — we only substitute `taste?` in actual code (outside `--` line comments, nestable
    `/- -/` block comments, and `"..."` string literals)."""
    by_pos = {w["pos"]: w["proof"] for w in winners if isinstance(w, dict) and "pos" in w}
    out = []
    i, n = 0, len(code)
    in_line_comment = False
    block_depth = 0
    in_string = False
    while i < n:
        two = code[i:i + 2]
        c = code[i]
        if in_line_comment:
            out.append(c)
            i += 1
            if c == "\n":
                in_line_comment = False
            continue
        if block_depth > 0:
            if two == "/-":
                block_depth += 1
                out.append(two)
                i += 2
                continue
            if two == "-/":
                block_depth -= 1
                out.append(two)
                i += 2
                continue
            out.append(c)
            i += 1
            continue
        if in_string:
            if c == "\\" and i + 1 < n:
                out.append(code[i:i + 2])
                i += 2
                continue
            if c == '"':
                in_string = False
            out.append(c)
            i += 1
            continue
        # normal code context
        if two == "--":
            in_line_comment = True
            out.append(two)
            i += 2
            continue
        if two == "/-":
            block_depth = 1
            out.append(two)
            i += 2
            continue
        if c == '"':
            in_string = True
            out.append(c)
            i += 1
            continue
        if code.startswith("taste?", i):
            # Byte offset of this token into `code` (the winners' `pos` is byte-based, UTF-8).
            off = len(code[:i].encode("utf-8"))
            if off in by_pos:
                proof = by_pos[off]
                if proof.strip():
                    # The recorded `c₁; c₂; …` sequence — drop it in verbatim (no `first`, no merge).
                    out.append(proof)
                else:
                    # Empty proof: `mvcgen` discharged every VC, so the trailing `taste?` ran on no
                    # goals. Prune the dangling `taste?` line for a clean `mvcgen [...]`.
                    while out and out[-1].strip() == "":
                        out.pop()
            else:
                # Unmatched `taste?` (e.g. inside prose, or no recorded proof) → keep it compiling.
                out.append("sorry")
            i += len("taste?")
            continue
        out.append(c)
        i += 1
    return "".join(out)

_USER_NAMESPACE = "PastaLean.User.Root"


def _append_counterexample_theorems(code, counterexamples):
    """For each goal `taste?` refuted with a kernel-checked counterexample, add
    `theorem <t>_counterexample : ¬ type_of% @<t> := by refute_at …` before the namespace closes, and
    drop `@[taste_ingr]` from `<t>`: a false, sorry'd statement must not join the simp set later proofs
    draw on. `type_of%` reads only the statement, so the new theorem does not depend on `<t>`'s sorry."""
    blocks = []
    for cex in counterexamples:
        decl = cex.get("decl") or ""
        short = decl[len(_USER_NAMESPACE) + 1:] if decl.startswith(_USER_NAMESPACE + ".") else decl
        proof = cex.get("proof") or ""
        if not short or not proof:
            continue
        names = [b.get("name", "?") for b in cex.get("binders") or []]
        witness = ", ".join(f"{n} = {v}" for n, v in zip(names, cex.get("python") or []))
        code = re.sub(rf"@\[taste_ingr\]\s*\n(\s*theorem\s+{re.escape(short)}\b)", r"\1", code)
        blocks.append(f"-- `{short}` is false: counterexample {witness} (Python values).\n"
                      f"theorem {short}_counterexample : ¬ type_of% @{short} := by\n  {proof}")
    if not blocks:
        return code
    end = f"end {_USER_NAMESPACE}"
    idx = code.rfind(end)
    insert = "\n\n".join(blocks) + "\n\n"
    return code[:idx] + insert + code[idx:] if idx >= 0 else code + "\n\n" + insert


def _newline_before_mvcgen_with(code):
    """Put a contract spec's `mvcgen … invariants` closer on its own line: the pretty-printer glues
    `with <closer>` straight onto the last `⌜…⌝` invariant bullet (rendering `…⌝with taste?`), which
    reads poorly. Break before `with` and align it under `mvcgen` (two spaces). Only the spec
    theorems emit `⌝` immediately followed by `with`, so this can't touch anything else."""
    return re.sub(r"⌝[^\S\n]*with\b", "⌝\n  with", code)


def _references_name(node, target):
    """Recursively check whether a JSON subtree references a `Name` with id `target`."""
    if isinstance(node, dict):
        if node.get("node_type") == "Name" and node.get("id") == target:
            return True
        return any(_references_name(v, target) for v in node.values())
    if isinstance(node, list):
        return any(_references_name(x, target) for x in node)
    return False


def _mutual_recursion_groups(body):
    """Map each top-level function name to its mutual-recursion group (a strongly-connected
    component of the call graph). Singletons are self- or non-recursive; groups of size >= 2 are
    mutually recursive and must be emitted together inside a Lean `mutual … end` block.

    The backend translates one top-level statement at a time, so it never sees two functions
    together; this whole-module analysis lives here and drives sending a group as one `Module`."""
    funcs = [
        (s.get("name"), s)
        for s in body
        if isinstance(s, dict) and s.get("node_type") == "FunctionDef" and isinstance(s.get("name"), str)
    ]
    names = [n for n, _ in funcs]
    reach = {n: {m for m in names if _references_name(b, m)} for n, b in funcs}
    # Transitive closure of "references".
    changed = True
    while changed:
        changed = False
        for n in names:
            for r in list(reach[n]):
                extra = reach.get(r, set()) - reach[n]
                if extra:
                    reach[n] |= extra
                    changed = True
    # SCC of n = every m that n reaches and that reaches n back.
    return {
        n: frozenset([n] + [m for m in reach[n] if m != n and n in reach.get(m, set())])
        for n in names
    }


def _collect_class_table(body):
    """Build {class_name: {methods, mutators, fields, bases}} from the module's ClassDefs, folding
    a single base class's members into each subclass (so inherited methods dispatch correctly)."""
    table = {}
    for s in body:
        if isinstance(s, dict) and s.get("node_type") == "ClassDef":
            table[s["name"]] = {
                "methods": set(m.get("name") for m in s.get("methods", [])),
                "mutators": set(s.get("mutators", [])),
                "value_mutators": set(s.get("value_mutators", [])),
                "fields": set(f.get("name") for f in s.get("fields", [])),
                "statics": set(s.get("staticmethods", [])) | set(s.get("classmethods", [])),
                "bases": [b.get("id") for b in s.get("bases", []) if isinstance(b, dict)],
            }
    for info in table.values():
        for base in info["bases"]:
            if base in table:
                info["methods"] |= table[base]["methods"]
                info["mutators"] |= table[base]["mutators"]
                info["value_mutators"] |= table[base]["value_mutators"]
                info["fields"] |= table[base]["fields"]
    return table


def _prune_inherited_fields(body):
    """Drop a subclass ClassDef's fields that are already declared by its base, so the emitted Lean
    `structure Sub extends Base` does not redeclare an inherited field (which Lean rejects)."""
    own = {}
    for s in body:
        if isinstance(s, dict) and s.get("node_type") == "ClassDef":
            own[s["name"]] = {f.get("name") for f in s.get("fields", [])}
            own[s["name"]] |= set()  # ensure a set even with no fields
    # Transitive base-field set per class (single inheritance).
    bases = {
        s["name"]: [b.get("id") for b in s.get("bases", []) if isinstance(b, dict)]
        for s in body
        if isinstance(s, dict) and s.get("node_type") == "ClassDef"
    }
    def base_fields(name, seen=None):
        seen = seen or set()
        acc = set()
        for base in bases.get(name, []):
            if base in own and base not in seen:
                seen.add(base)
                acc |= own[base] | base_fields(base, seen)
        return acc
    for s in body:
        if isinstance(s, dict) and s.get("node_type") == "ClassDef":
            inherited = base_fields(s["name"])
            if inherited:
                s["fields"] = [f for f in s.get("fields", []) if f.get("name") not in inherited]


def _method_owner_index(table):
    """Map a method name to its class when exactly one class declares it (ambiguous names omitted).
    Used to resolve a method-call receiver's class when its variable type is otherwise unknown."""
    owners = {}
    for cname, info in table.items():
        for m in info["methods"]:
            owners.setdefault(m, set()).add(cname)
    return {m: next(iter(cs)) for m, cs in owners.items() if len(cs) == 1}


def _stamp_class_dispatch(ast_json):
    """Annotate Call nodes with class-dispatch hints so the Lean backend (which sees one statement
    at a time, with no shared state) can lower them deterministically:
      * instantiation `C(..)`  -> `_class_ctor: "C"`
      * method call `obj.m(..)` -> `_receiver_class: "C"`, `_is_mutator: bool`
    Receiver class is resolved from `self` (the enclosing class), tracked `x = C(..)` bindings,
    typed parameters, or a method name unique to one class."""
    if ast_json.get("node_type") != "Module":
        return ast_json
    body = ast_json.get("body", [])
    table = _collect_class_table(body)
    if not table:
        return ast_json
    _prune_inherited_fields(body)
    owners = _method_owner_index(table)

    def ctor_class_of(func, current_class):
        if isinstance(func, dict) and func.get("node_type") == "Name":
            fid = func.get("id")
            if fid in table:
                return fid
            if fid == "cls" and current_class:
                return current_class
        return None

    def receiver_class_of(recv, scope, current_class, method):
        if isinstance(recv, dict) and recv.get("node_type") == "Name":
            rid = recv.get("id")
            if rid == "self" and current_class:
                return current_class
            if rid in scope:
                return scope[rid]
        if method in owners:
            return owners[method]
        return None

    def walk_expr(node, scope, current_class):
        """Stamp Calls anywhere inside an expression (scope is read-only here)."""
        if isinstance(node, list):
            for x in node:
                walk_expr(x, scope, current_class)
            return
        if not isinstance(node, dict):
            return
        if node.get("node_type") == "Call":
            func = node.get("func")
            cls = ctor_class_of(func, current_class)
            if cls is not None:
                node["_class_ctor"] = cls
            elif isinstance(func, dict) and func.get("node_type") == "Attribute":
                method = func.get("attr")
                recv = func.get("value")
                # `ClassName.method(...)` (static, classmethod, or an unbound call passing an
                # explicit instance) calls `C.method` directly without prepending a receiver.
                if (isinstance(recv, dict) and recv.get("node_type") == "Name"
                        and recv.get("id") in table
                        and method in table[recv["id"]]["methods"]):
                    node["_static_class"] = recv["id"]
                else:
                    rcls = receiver_class_of(recv, scope, current_class, method)
                    if rcls is not None and method in table.get(rcls, {}).get("methods", set()):
                        node["_receiver_class"] = rcls
                        node["_is_mutator"] = method in table[rcls]["mutators"]
                        node["_is_value_mutator"] = method in table[rcls]["value_mutators"]
        for v in node.values():
            walk_expr(v, scope, current_class)

    def param_scope(funcdef):
        """Seed a function scope with parameters whose annotation names a known class."""
        sc = {}
        args = (funcdef.get("args") or {}).get("args", [])
        for a in args:
            ann = a.get("annotation")
            if not isinstance(ann, dict):
                continue
            # `p: C` or the forward reference `p: "C"`.
            cname = ann.get("id") if ann.get("node_type") == "Name" else (
                ann.get("value") if ann.get("node_type") == "Constant" else None)
            if cname in table:
                sc[a.get("arg")] = cname
        return sc

    def walk_stmts(stmts, scope, current_class):
        for stmt in stmts:
            if not isinstance(stmt, dict):
                continue
            nt = stmt.get("node_type")
            if nt == "ClassDef":
                cname = stmt.get("name")
                for m in stmt.get("methods", []):
                    msc = param_scope(m)
                    walk_stmts(m.get("body", []), msc, cname)
                continue
            if nt in ("FunctionDef", "AsyncFunctionDef"):
                walk_stmts(stmt.get("body", []), param_scope(stmt), current_class)
                continue
            # Stamp every expression in the statement, then learn `x = C(..)` bindings.
            walk_expr(stmt, scope, current_class)
            if nt == "Assign":
                target = stmt.get("target")
                value = stmt.get("value")
                if (isinstance(target, dict) and target.get("node_type") == "Name"
                        and isinstance(value, dict) and value.get("node_type") == "Call"):
                    cls = ctor_class_of(value.get("func"), current_class)
                    if cls is not None:
                        scope[target["id"]] = cls
            # Recurse into compound-statement blocks (their bodies share this scope).
            for block_attr in ("body", "orelse", "finalbody"):
                blk = stmt.get(block_attr)
                if isinstance(blk, list):
                    walk_stmts(blk, scope, current_class)
            for handler in stmt.get("handlers", []) or []:
                if isinstance(handler, dict):
                    walk_stmts(handler.get("body", []), scope, current_class)

    walk_stmts(body, {}, None)
    return ast_json



# --------------------------------------------------------------------------------------------
# Top-level mutated-parameter threading
# --------------------------------------------------------------------------------------------

def _target_root_name(target):
    """Root `Name` id of `x`, `x[i]`, `x.f`, `x[i].g`; `None` if not rooted at a plain name."""
    while isinstance(target, dict) and target.get("node_type") in ("Subscript", "Attribute"):
        target = target.get("value")
    if isinstance(target, dict) and target.get("node_type") == "Name":
        return target.get("id")
    return None


def _target_in_place_roots(target):
    """Names an assign target mutates IN PLACE (`xs[i] = v`, `xs.f = v`, or a tuple of those).
    A bare `Name` target is a local REBIND, which never reaches the caller, so it is excluded —
    the same split `targetInPlaceMutates` makes on the Lean side."""
    roots = set()
    if not isinstance(target, dict):
        return roots
    node_type = target.get("node_type")
    if node_type in ("Subscript", "Attribute"):
        root = _target_root_name(target)
        if root:
            roots.add(root)
    elif node_type in ("Tuple", "List"):
        for elt in target.get("elts", []):
            roots |= _target_in_place_roots(elt)
    return roots


def _nodes_in_place_mutations(nodes, thread_table, chained_targets=True):
    """Names the IR `nodes` mutate in place. `thread_table` maps a top-level function name to the
    parameter positions it threads, so a call `g(xs, …)` to an already-threading `g` counts as
    mutating `xs` — this is what carries `_siftdown`'s mutation out through `heappush`."""
    mutated = set()
    for node in nodes:
        node_type = node.get("node_type")
        if node_type in ("Assign", "AnnAssign", "AugAssign"):
            mutated |= _target_in_place_roots(node.get("target"))
            # A chained assignment (`m = d[k] = v`) carries a `targets` list instead of one `target`;
            # `chained_targets=False` leaves those targets out.
            if chained_targets:
                for target in node.get("targets", []) or []:
                    mutated |= _target_in_place_roots(target)
        elif node_type == "Delete":
            # `del xs[0]` / `del d[k]` mutates the container through a subscript, exactly as an
            # indexed write does; `del x` on a bare name only unbinds a local.
            for target in node.get("targets", []):
                mutated |= _target_in_place_roots(target)
        elif node_type == "Call":
            func = node.get("func")
            if not isinstance(func, dict):
                continue
            args = node.get("args", [])
            # A library mutator rebuilds its first argument, whichever spelling the call used
            # (`heapq.heappush(xs, v)` or a bare `heappush(xs, v)`).
            if is_library_mutator_call(func):
                root = args and _target_root_name(args[0])
                if root:
                    mutated.add(root)
            if func.get("node_type") == "Attribute":
                if func.get("attr") in _MUTATING_METHODS:
                    root = _target_root_name(func.get("value"))
                    if root:
                        mutated.add(root)
            elif func.get("node_type") == "Name":
                for pos in thread_table.get(func.get("id"), ()):
                    if pos < len(args):
                        root = _target_root_name(args[pos])
                        if root:
                            mutated.add(root)
    return mutated


def _body_rebinds_name(nodes, name):
    """Does any node rebind `name` with a plain `name = …`? Twin of `bodyReboundsName`
    (`PyGens/UseCases/ControlFlow.lean`): a rebind gives a loop variable a fresh value, so the loop
    writes nothing back."""
    for node in nodes:
        if node.get("node_type") != "Assign":
            continue
        targets = [node.get("target"), *(node.get("targets") or [])]
        if any(_node_type(t) == "Name" and t.get("id") == name for t in targets):
            return True
    return False


def _body_grows_name(nodes, name):
    """Does any node grow the list `name` (`name.append(…)`, `name.extend(…)`, `name += …`)? Twin of
    `bodyGrowsListVar` (`ControlFlow.lean`): a loop that grows the list it walks re-reads it each
    step, so it has no element write-back."""
    for node in nodes:
        node_type = node.get("node_type")
        if node_type == "AugAssign":
            target = node.get("target")
            if _node_type(target) == "Name" and target.get("id") == name:
                return True
        elif node_type == "Call":
            func = node.get("func")
            if (
                _node_type(func) == "Attribute"
                and func.get("attr") in ("append", "extend")
                and _node_type(func.get("value")) == "Name"
                and func["value"].get("id") == name
            ):
                return True
    return False


def _body_has_loop_exit(nodes):
    """Does any node `break` or `continue`? Twin of the `Break`/`Continue` guard in
    `forElemWriteback?` (`ControlFlow.lean`)."""
    return any(node.get("node_type") in ("Break", "Continue") for node in nodes)


def _body_mutates_element(nodes, name, thread_table, rebound_positions):
    """Does any node change the loop variable `name` in place? Follows `bodyMutatesElemStrict`
    (`ControlFlow.lean`): an indexed or attribute write rooted at `name`, a receiver-changing method
    called on `name`, or a call that hands `name` to a threaded position. A bare `name += …` does not
    count, although the generator's plain list loop writes it back: that loop does so for an int element
    too, and threading the list would hand the rebound ints to the caller. Handing the bare `name` to a
    position the callee may hand back as a copy (`rebound_positions`) changes the copy, not the element.
    `del name[k]` and the heapq functions do not count: the generator writes neither back."""
    for node in nodes:
        node_type = node.get("node_type")
        if node_type in ("Assign", "AugAssign"):
            targets = [node.get("target"), *(node.get("targets") or [])]
            if any(name in _target_in_place_roots(target) for target in targets):
                return True
        elif node_type == "Call":
            func = node.get("func")
            if _node_type(func) == "Attribute":
                receiver = func.get("value")
                # `bodyMutatesElemWith` reads `Libraries.isBuiltinMutator`, the table this set mirrors.
                if (
                    func.get("attr") in _MUTATING_METHODS
                    and _node_type(receiver) == "Name"
                    and receiver.get("id") == name
                ):
                    return True
            elif _node_type(func) == "Name":
                callee = func.get("id")
                args = node.get("args") or []
                for pos in thread_table.get(callee, ()):
                    if pos >= len(args) or _target_root_name(args[pos]) != name:
                        continue
                    if _node_type(args[pos]) != "Name" or pos not in rebound_positions.get(callee, ()):
                        return True
    return False


def _rebound_names(fn):
    """Names `fn` binds afresh anywhere in its body: plain and annotated assignment, `for` and walrus
    targets, `del`, `with … as` and `except … as`. A parameter in this set may name a copy by the time
    the function changes it. Nested function bodies are read too, which can only make the set larger."""
    names = set()
    for node in _walk_json_nodes(fn.get("body", [])):
        node_type = _node_type(node)
        if node_type in ("Assign", "AnnAssign", "For", "NamedExpr"):
            for target in [node.get("target"), *(node.get("targets") or [])]:
                names |= _target_assigned_names(target)
        elif node_type == "Delete":
            for target in node.get("targets") or []:
                names |= _target_assigned_names(target)
        elif node_type == "withitem":
            names |= _target_assigned_names(node.get("optional_vars"))
        elif node_type == "ExceptHandler" and isinstance(node.get("name"), str):
            names.add(node["name"])
    return names


# Builtins that change none of their arguments and keep none of them: what a parameter a function has
# copied may still be handed to (`_param_copied_first`). Some of them (`max`, `sorted`) return an element.
_COPY_READERS = frozenset({
    "abs", "all", "any", "bool", "dict", "enumerate", "float", "int", "isinstance", "len", "list", "max",
    "min", "print", "range", "repr", "reversed", "set", "sorted", "str", "sum", "tuple", "zip",
})
# The readers whose result is never an element of their argument or a container that holds one.
_COPY_SCALAR_READERS = frozenset({"abs", "all", "any", "bool", "float", "int", "isinstance", "len", "repr", "str"})
# The builtins that `p = list(p)` and its like copy a parameter with.
_COPY_CALLS = frozenset({"list", "dict", "set", "sorted"})
_COPY_OPAQUE = frozenset({
    "Lambda", "NamedExpr", "Yield", "YieldFrom", "Await", "FunctionDef", "AsyncFunctionDef", "ClassDef",
})


def _ir_values(node):
    """The values under one IR dict: every value of a plain map, such as a call's keywords, and every value of
    a node but its `_` annotations."""
    node_type = node.get("node_type")
    return [
        value for key, value in node.items()
        if node_type is None or not (isinstance(key, str) and key.startswith("_"))
    ]


def _mentions_name(node, name):
    """Whether the name `name` occurs anywhere under `node`."""
    if isinstance(node, list):
        return any(_mentions_name(item, name) for item in node)
    if not isinstance(node, dict):
        return False
    if node.get("node_type") == "Name" and node.get("id") == name:
        return True
    return any(_mentions_name(value, name) for value in _ir_values(node))


def _copy_builtin(func, names, shadowed):
    """Whether `func` is one of the builtins `names`, called by a name the program never binds."""
    return _node_type(func) == "Name" and func.get("id") in names and func.get("id") not in shadowed


def _copy_reads_only(node, param, shadowed):
    """Whether evaluating `node` changes neither the copy that `param` names nor any of its elements, and binds
    none of them to a name: each call whose arguments name `param` is a builtin reader or a method called on
    `param` itself, a comprehension that names `param` calls builtin readers only, and no lambda, `:=`,
    `yield` or nested definition names it. Where the value then goes is for the caller to check."""
    if isinstance(node, list):
        return all(_copy_reads_only(item, param, shadowed) for item in node)
    if not isinstance(node, dict) or not _mentions_name(node, param):
        return True
    node_type = node.get("node_type")
    if node_type in _COPY_OPAQUE:
        return False
    if node_type in _ALIAS_COMPS:
        return all(
            _node_type(n) not in _COPY_OPAQUE
            and (_node_type(n) != "Call" or _copy_builtin(n.get("func"), _COPY_READERS, shadowed))
            for n in _walk_json_nodes(node)
        )
    if node_type == "Call":
        func = node.get("func")
        on_copy = _node_type(func) == "Attribute" and _alias_is_name(func.get("value"), param)
        if not (on_copy or _copy_builtin(func, _COPY_READERS, shadowed)):
            return False
    return all(_copy_reads_only(value, param, shadowed) for value in _ir_values(node))


def _copy_scalar(node, param, shadowed):
    """Whether `node` reads `param` into a value that holds none of its elements: a comparison, a `not`, or a
    builtin that returns a number, a bool or a string."""
    node_type = _node_type(node)
    if not (
        node_type == "Compare"
        or (node_type == "UnaryOp" and node.get("op") == "not")
        or (node_type == "Call" and _copy_builtin(node.get("func"), _COPY_SCALAR_READERS, shadowed))
    ):
        return False
    return _copy_reads_only(node, param, shadowed)


def _copy_of_param(value, param, shadowed):
    """Whether `value` builds a new container from the one `param` names: `list(param)`, `dict(param)`,
    `set(param)`, `sorted(param)`, `param.copy()` or a slice of `param`. The last two copy only when no
    class of the program defines `copy` or `__getitem__` (`shadowed` holds the method names too), since
    such a method may hand back the object itself."""
    node_type = _node_type(value)
    if node_type == "Call":
        func, args = value.get("func"), value.get("args") or []
        if value.get("keywords"):
            return False
        if _copy_builtin(func, _COPY_CALLS, shadowed):
            return len(args) == 1 and _alias_is_name(args[0], param)
        return (
            _node_type(func) == "Attribute" and func.get("attr") == "copy" and not args
            and _alias_is_name(func.get("value"), param) and "copy" not in shadowed
        )
    if node_type == "Subscript":
        index = value.get("slice")
        return (
            _alias_is_name(value.get("value"), param) and _node_type(index) == "Slice"
            and not _mentions_name(index, param) and "__getitem__" not in shadowed
        )
    return False


def _copy_target_ok(target, value, param, shadowed, augmented):
    """Whether storing `value` into `target` (`augmented` for `+=` and its like), after `param` was bound to a
    copy, keeps to the uses `_param_copied_first` allows."""
    scalar = not _mentions_name(value, param) or _copy_scalar(value, param, shadowed)
    node_type = _node_type(target)
    if node_type == "Name":
        if target.get("id") != param:
            return scalar
        if augmented:
            return _copy_reads_only(value, param, shadowed)  # `param += ...` grows the copy itself
        return scalar or _copy_of_param(value, param, shadowed)
    if node_type in ("Subscript", "Attribute") and _alias_is_name(target.get("value"), param):
        # a store into a slot of the copy replaces what the slot holds; `+=` there may grow a shared element
        if augmented or node_type == "Attribute":
            return False
        return _copy_reads_only(target.get("slice"), param, shadowed) and _copy_reads_only(
            value, param, shadowed
        )
    if node_type in ("Subscript", "Attribute"):
        # a store into an object whose expression names the copy (`param[0][0] = v`, `param[0].f = v`,
        # `max(param)[0] = v`) may change an element, which the shallow copy shares with the caller's object
        if _mentions_name(target.get("value"), param):
            return False
        return _copy_reads_only(target, param, shadowed) and scalar
    return not _mentions_name(target, param) and not _mentions_name(value, param)


def _copy_stmt_ok(stmt, param, shadowed):
    """Whether the statement `stmt`, run after `param` was bound to a copy, keeps to the uses
    `_param_copied_first` allows."""
    if not _mentions_name(stmt, param):
        return True

    def block(*keys):
        return all(_copy_stmt_ok(s, param, shadowed) for key in keys for s in stmt.get(key) or [])

    node_type = stmt.get("node_type")
    if node_type in ("Expr", "Return"):
        return _copy_reads_only(stmt.get("value"), param, shadowed)
    if node_type == "Assign":
        if stmt.get("targets"):
            return False
        return _copy_target_ok(stmt.get("target"), stmt.get("value"), param, shadowed, False)
    if node_type == "AugAssign":
        return _copy_target_ok(stmt.get("target"), stmt.get("value"), param, shadowed, True)
    if node_type == "Delete":
        return all(
            _alias_is_name(t, param)
            or not _mentions_name(t, param)
            or (
                _node_type(t) == "Subscript" and _alias_is_name(t.get("value"), param)
                and _copy_reads_only(t.get("slice"), param, shadowed)
            )
            for t in stmt.get("targets") or []
        )
    if node_type in ("If", "While"):
        return _copy_reads_only(stmt.get("test"), param, shadowed) and block("body", "orelse")
    if node_type == "Assert":
        return _copy_reads_only([stmt.get("test"), stmt.get("msg")], param, shadowed)
    if node_type == "For":
        # the loop variable would hold the copy's elements
        if _mentions_name([stmt.get("target"), stmt.get("iter")], param):
            return False
        return block("body", "orelse")
    if node_type == "Try":
        handlers = [h for h in stmt.get("handlers") or [] if isinstance(h, dict)]
        return (
            block("body", "orelse", "finalbody")
            and all(_copy_reads_only(h.get("type"), param, shadowed) for h in handlers)
            and all(_copy_stmt_ok(s, param, shadowed) for h in handlers for s in h.get("body") or [])
        )
    return False


def _param_copied_first(fn, param, shadowed):
    """Whether the function `fn` binds its parameter `param` to a new container before any other statement
    names it, and from then on changes neither the caller's object nor any of its elements: the first
    statement of the body that names `param` is `param = list(param)` (or `dict`, `set`, `sorted`,
    `param.copy()`, a slice), and after it `param` is only read by builtins that change and keep nothing,
    changed through itself (a method called on it, a store into or `del` of one of its slots, `param += ...`),
    read into a number, bool or string, rebound, tested or returned. No other name can then hold the caller's
    object or one of its elements, so the copy is all the function changes. `shadowed` holds the names the
    program binds, which are not builtins, and the method names its classes define. The shapes are few on
    purpose: any other use counts as a change."""
    body = [stmt for stmt in fn.get("body") or [] if isinstance(stmt, dict)]
    first = next((i for i, stmt in enumerate(body) if _mentions_name(stmt, param)), None)
    if first is None:
        return False
    copy = body[first]
    if not (
        copy.get("node_type") == "Assign" and not copy.get("targets")
        and _alias_is_name(copy.get("target"), param)
        and _copy_of_param(copy.get("value"), param, shadowed)
    ):
        return False
    return all(_copy_stmt_ok(stmt, param, shadowed) for stmt in body[first + 1:])


def _stmts_definitely_return(stmts):
    """Does the statement list return or raise on every path? The part of
    `statementListDefinitelyReturns` (`PyGens/Core/Utils.lean`) that reads `return`, `raise` and an `if`
    whose two branches both return. It accepts nothing that check refuses, so a function it accepts is
    never refused for falling off the end once it is threaded."""
    for stmt in stmts or []:
        node_type = _node_type(stmt)
        if node_type in ("Return", "Raise"):
            return True
        if (
            node_type == "If"
            and stmt.get("orelse")
            and _stmts_definitely_return(stmt.get("body"))
            and _stmts_definitely_return(stmt.get("orelse"))
        ):
            return True
    return False


def _loop_write_back_shape(loop, class_methods):
    """`(pairs, kind)` for a `for` loop of a shape the code generator writes elements back from, else
    `None`. `pairs` lists `(element name, container name)`; `kind` is `"list"` for `for e in xs:`
    (`forElemWriteback?`), `"dict"` for `for v in d.values():` and `for k, v in d.items():`
    (`forDictWriteback?`, which names the value variable `v`), and `"pair"` for `for a, e in zip(xs, ys):`
    and `for i, e in enumerate(xs):` (`forPairWriteback?`). Twins of those predicates' shape checks, in
    `PyGens/UseCases/ControlFlow.lean`. `enumerate`'s second argument is its start value, which the store
    position never reads. The generator skips a `values()` or `items()` call that class dispatch resolves
    to a method; this scan runs before that dispatch, so it skips the view name altogether when a class of
    the module defines a method of that name (`class_methods`)."""
    target, iterable = loop.get("target"), loop.get("iter")
    if _node_type(iterable) == "Name":
        if _node_type(target) == "Name":
            return [(target["id"], iterable["id"])], "list"
        return None
    if _node_type(iterable) != "Call":
        return None
    func, args = iterable.get("func"), iterable.get("args") or []
    if _node_type(func) == "Attribute":
        if args or _node_type(func.get("value")) != "Name" or func.get("attr") in class_methods:
            return None
        container = func["value"]["id"]
        if func.get("attr") == "values" and _node_type(target) == "Name":
            return [(target["id"], container)], "dict"
        elts = target.get("elts") or [] if _node_type(target) == "Tuple" else []
        if func.get("attr") == "items" and len(elts) == 2 and all(_node_type(e) == "Name" for e in elts):
            return [(elts[1]["id"], container)], "dict"
        return None
    if _node_type(func) == "Name" and func.get("id") in ("zip", "enumerate"):
        elts = target.get("elts") or [] if _node_type(target) == "Tuple" else []
        walked = args[:1] if func["id"] == "enumerate" else args
        if not all(_node_type(node) == "Name" for node in (*walked, *elts)):
            return None
        names, sources = [elt["id"] for elt in elts], [arg["id"] for arg in walked]
        if func["id"] == "zip" and len(sources) >= 2 and len(sources) == len(names):
            return list(zip(names, sources)), "pair"
        if func["id"] == "enumerate" and len(args) <= 2 and len(sources) == 1 and len(names) == 2:
            return [(names[1], sources[0])], "pair"
    return None


def _loop_write_back_roots(loop, thread_table, rebound_positions, class_methods):
    """Containers a `for` loop writes its mutated elements back into. Value semantics hands the loop
    body a copy of each element, so `for e in xs: stamp(e, 7)` stores the changed `e` back into `xs`
    (`forElemWriteback?` in `ControlFlow.lean`), which makes the loop a mutation of `xs`, and of the
    caller's list when `xs` is a parameter. Same shapes as the generator's predicates, with those of their
    guards that do not depend on `thread_table`: the body mutates the element in place without rebinding
    it and has no `break`/`continue`; a list loop does not grow the list it walks; a pair loop does not
    grow any container it walks or name one twice. The generator's further veto, a stored container the
    body also changes directly, is not copied: what counts as a change grows with `thread_table`, so the
    veto could drop a root an earlier round added and keep the fixpoint from settling. Leaving it out loses
    nothing: the generator refuses such a loop loudly (`forLostWriteback?`), and a container the body
    changes directly is a change the function makes anyway."""
    shape = _loop_write_back_shape(loop, class_methods)
    if shape is None:
        return set()
    pairs, kind = shape
    body = [
        node
        for stmt in loop.get("body", [])
        for node in _walk_json_nodes(stmt, skip_nested_function_bodies=True)
    ]
    writes = [
        (element, container)
        for element, container in pairs
        if _body_mutates_element(body, element, thread_table, rebound_positions)
        and not _body_rebinds_name(body, element)
    ]
    containers = [container for _, container in pairs]
    if (
        not writes
        or _body_has_loop_exit(body)
        or (kind == "list" and _body_grows_name(body, containers[0]))
        or (kind == "pair" and any(_body_grows_name(body, c) for c in containers))
        or (kind == "pair" and len(set(containers)) != len(containers))
    ):
        return set()
    return {container for _, container in writes}


def _body_in_place_mutations(fn, thread_table, rebound_positions, class_methods):
    """Names `fn`'s own body mutates in place: what its statements mutate directly, plus the
    containers its `for` loops write mutated elements back into."""
    mutated = _nodes_in_place_mutations(_func_own_body_nodes(fn), thread_table)
    for node in _func_own_body_nodes(fn):
        if node.get("node_type") == "For":
            mutated |= _loop_write_back_roots(node, thread_table, rebound_positions, class_methods)
    return mutated


def _threading_fixpoint(funcs, params, scan):
    """The parameter positions each function of `funcs` threads: the least table in which every function
    threads the parameters that `scan(name, fn, table)` names for it. `scan` must name at least the
    parameters it named under a smaller `table`; then each round's positions contain the previous round's,
    and the loop stops after at most one changing round per parameter."""
    table = {name: [] for name in funcs}
    changed = True
    while changed:
        changed = False
        for name, fn in funcs.items():
            mutated = scan(name, fn, table)
            positions = [i for i, p in enumerate(params[name]) if p and p in mutated]
            if positions != table[name]:
                table[name] = positions
                changed = True
    return table


def _name_used_as_value(module_json, name):
    """Is `name` referenced anywhere other than the callee position of a call? Threading changes a
    function's result shape, so a reference that escapes as a value (`sorted(xs, key=f)`, `g = f`)
    cannot be threaded — the same case `closureConvertFunction` refuses for nested helpers."""
    for node in _walk_json_nodes(module_json):
        if not isinstance(node, dict) or node.get("node_type") != "Name":
            continue
        if node.get("id") != name:
            continue
        if not node.get("_callee_position"):
            return True
    return False


def _mark_callee_positions(module_json):
    """Stamp `_callee_position` on each `Call.func` that is a plain `Name`, so `_name_used_as_value`
    can tell a call from a reference. Removed again once the analysis is done."""
    for node in _walk_json_nodes(module_json):
        if isinstance(node, dict) and node.get("node_type") == "Call":
            func = node.get("func")
            if isinstance(func, dict) and func.get("node_type") == "Name":
                func["_callee_position"] = True


def _clear_callee_positions(module_json):
    for node in _walk_json_nodes(module_json):
        if isinstance(node, dict):
            node.pop("_callee_position", None)


def annotate_threaded_params(module_json):
    """Thread a TOP-LEVEL function's mutated parameters back to its callers.

    Python passes containers by reference, so `def push(h, x): h.append(x)` is visible to the caller.
    Lean has no such thing under value semantics, so the mutated parameter is handed back on the
    return and every call site rebinds it — exactly what `closureConvertFunction` already does for
    NESTED helpers (`ClosureConvert.lean`), what the class table does for self-mutating METHODS, and
    what `Libraries/Mutator.lean` does for library mutators like `heappush`. Without it a top-level
    mutator silently compiles to a no-op.

    Stamps `_threaded_params` (the mutated parameter names, in parameter order) on the `FunctionDef`
    and on every `Call` to it; the Lean backend, which sees one top-level statement at a time, reads
    the stamp instead of re-deriving the whole-module fact."""
    if not (isinstance(module_json, dict) and module_json.get("node_type") == "Module"):
        return
    body = module_json.get("body", [])
    funcs = {
        stmt["name"]: stmt
        for stmt in body
        if isinstance(stmt, dict)
        and stmt.get("node_type") == "FunctionDef"
        and isinstance(stmt.get("name"), str)
    }
    if not funcs:
        return
    params = {
        name: [a.get("arg") for a in (fn.get("args") or {}).get("args", []) if isinstance(a, dict)]
        for name, fn in funcs.items()
    }
    class_methods = set()
    for info in _collect_class_table(body).values():
        class_methods |= info["methods"]

    # A function that returns a value but can fall off its end is refused once it threads anything.
    direct_table = _threading_fixpoint(
        funcs,
        params,
        lambda name, fn, table: _nodes_in_place_mutations(
            _func_own_body_nodes(fn), table, chained_targets=False
        ),
    )
    falls_off = {
        name
        for name, fn in funcs.items()
        if _has_valued_return(fn) and not _stmts_definitely_return(fn.get("body"))
    }

    def mutation_scan(copy_positions):
        def scan(name, fn, table):
            if name in falls_off:
                return {params[name][i] for i in direct_table[name]}
            return _body_in_place_mutations(fn, table, copy_positions, class_methods)

        return scan

    # With no copy positions, every call that hands a loop variable to a threaded position counts as a
    # change of it, so `upper` threads at least every position that the table below threads.
    upper = _threading_fixpoint(funcs, params, mutation_scan({}))

    # Positions a function may hand back as a copy (`row = list(row)`), directly or via a callee.
    rebound_positions = {}
    for name, fn in funcs.items():
        rebound = _rebound_names(fn)
        rebound_positions[name] = {i for i, p in enumerate(params[name]) if p and p in rebound}
    grown = True
    while grown:
        grown = False
        for name, fn in funcs.items():
            for node in _func_own_body_nodes(fn):
                if node.get("node_type") != "Call" or _node_type(node.get("func")) != "Name":
                    continue
                callee = node["func"].get("id")
                args = node.get("args") or []
                for j in sorted(rebound_positions.get(callee, ())):
                    if j >= len(args) or _node_type(args[j]) != "Name" or j not in upper.get(callee, ()):
                        continue
                    for i, p in enumerate(params[name]):
                        if p and p == args[j].get("id") and i not in rebound_positions[name]:
                            rebound_positions[name].add(i)
                            grown = True

    # Monotone fixpoint: a function threads a parameter it mutates directly, or passes to a
    # function that threads that position.
    table = _threading_fixpoint(funcs, params, mutation_scan(rebound_positions))

    # Of those, the positions at which a function may change the caller's object itself, or one of its
    # elements, rather than only a copy it makes first (`row = list(row)` before anything else names `row`).
    # A function that passes its parameter on to such a copying position changes nothing of the caller's
    # either. The aliasing check counts a call as a write to its argument at these positions only.
    module_bound = _alias_scope_names(body)[0] | class_methods
    copied = {
        name: {
            params[name][i]
            for i in table[name]
            if i in rebound_positions[name]
            and _param_copied_first(
                fn,
                params[name][i],
                module_bound | _alias_scope_names(fn.get("body") or [])[0] | set(params[name]),
            )
        }
        for name, fn in funcs.items()
    }
    scan_threaded = mutation_scan(rebound_positions)
    shared = _threading_fixpoint(
        funcs, params, lambda name, fn, current: scan_threaded(name, fn, current) - copied[name]
    )

    threaded = {name: pos for name, pos in table.items() if pos}
    if not threaded:
        return

    _mark_callee_positions(module_json)
    try:
        for name in sorted(threaded):
            if _name_used_as_value(module_json, name):
                mutated = ", ".join(params[name][i] for i in threaded[name])
                # Dropping the threading does not degrade to `pyUnsupported` — it emits
                # `let _ := f xs v`, which COMPILES and silently discards the mutation. That is a
                # wrong answer, not a missing feature, so strict mode refuses rather than warns.
                if not _BEST_EFFORT:
                    raise NotImplementedError(
                        f"'{name}' mutates parameter(s) {mutated} but is also used as a value "
                        f"(assigned, passed or returned), so the mutation cannot be threaded back "
                        f"to its callers. Translating it anyway would silently drop the mutation. "
                        f"Call '{name}' directly instead of binding it to a name."
                    )
                logger.warning(
                    "'%s' mutates parameter(s) %s but is also used as a value; leaving it "
                    "unthreaded — THE GENERATED CODE WILL SILENTLY DROP THE MUTATION and is not a "
                    "faithful translation. Re-run with --strict to refuse instead.",
                    name, mutated,
                )
                del threaded[name]
    finally:
        _clear_callee_positions(module_json)
    if not threaded:
        return

    for name, positions in threaded.items():
        funcs[name]["_threaded_params"] = [params[name][i] for i in positions]

    # The Lean backend sees one top-level statement at a time, so a call site must carry everything
    # the rewrite needs about its callee: which parameters come back, the callee's full parameter
    # list (arity), and whether a value rides in front of them on the return tuple.
    for node in _walk_json_nodes(module_json):
        if not isinstance(node, dict) or node.get("node_type") != "Call":
            continue
        func = node.get("func")
        if not isinstance(func, dict) or func.get("node_type") != "Name":
            continue
        callee = func.get("id")
        positions = threaded.get(callee)
        if not positions:
            continue
        node["_threaded_params"] = [params[callee][i] for i in positions]
        node["_threaded_positions"] = list(positions)
        node["_threaded_origparams"] = [p for p in params[callee] if p]
        node["_threaded_has_value"] = _has_valued_return(funcs[callee])
        # Threaded parameters the callee changes in place and never hands back as a copy.
        node["_threaded_inplace"] = [
            params[callee][i] for i in positions if i not in rebound_positions[callee]
        ]
        # Threaded positions at which the callee may change the caller's object or one of its elements, not
        # only a copy it makes first (read by `check_value_semantics_aliasing`).
        node["_threaded_shared_positions"] = [i for i in positions if i in shared[callee]]


def _has_valued_return(fn):
    """Does `fn`'s own body `return` a value anywhere? A threaded function that also returns a value
    hands back `(value, …threaded)`, so the call site has to unpack one element further."""
    for node in _func_own_body_nodes(fn):
        if (
            isinstance(node, dict)
            and node.get("node_type") == "Return"
            and node.get("value") not in (None, {})
        ):
            return True
    return False


# --------------------------------------------------------------------------------------------
# Aliasing under value semantics
# --------------------------------------------------------------------------------------------
# The default translation gives every binding its own copy, so a write through one name is not seen
# through another name for the same Python object, and `is` and `id()` have no object to compare.
# `check_value_semantics_aliasing` finds the programs whose output that changes and rejects them rather
# than translate them wrongly; `--heap` is the reference-semantics mode for the aliasing cases.


class _AliasError(Exception):
    """A shape the value-semantics translation cannot carry. The message is the error the user sees."""


_ALIAS_COPY_CALLS = {"list": "list", "sorted": "list", "dict": "dict", "set": "set", "tuple": "tuple"}
_ALIAS_LIST_ANNS = frozenset({"list", "List", "MutableSequence", "deque", "Deque"})
_ALIAS_DICT_ANNS = frozenset(
    {"dict", "Dict", "MutableMapping", "defaultdict", "DefaultDict", "OrderedDict", "Counter"}
)
_ALIAS_SET_ANNS = frozenset({"set", "Set", "MutableSet"})
_ALIAS_SCALAR_ANNS = frozenset({"int", "float", "str", "bool", "bytes", "complex"})
_ALIAS_COMPS = ("ListComp", "SetComp", "DictComp", "GeneratorExp")
_ALIAS_BLOCK_KEYS = frozenset({"body", "orelse", "finalbody", "handlers", "cases"})
_ALIAS_ELEM_KEY = ("?", None, "...")  # any element of a container, such as the one a loop variable holds
_ALIAS_LOOP_PASSES = 8  # the most passes a loop body is walked before the check gives up on the loop
_ALIAS_DEEPER_PASSES = 2  # the passes on which a name a loop moves deeper into its object is followed
_ALIAS_REGION_CAP = 4  # the most separate regions an out-of-date name keeps before they are joined into one
# The methods through which the loop generator sees a loop variable changed in place
# (`bodyMutatesElemInPlace` in PastaLean/PyGens/UseCases/ControlFlow.lean) are `_MUTATING_METHODS`,
# which `set_mutating_methods` fills from the same Lean table (`Libraries.isBuiltinMutator`).


def _alias_head(line):
    return f"line {line}: " if line else ""


def _alias_annotation_flavor(ann, class_names):
    """The kind of value an annotation names: list, dict, set, obj (a user class), scalar, or None."""
    if isinstance(ann, dict) and ann.get("node_type") == "Subscript":
        ann = ann.get("value")
    if not isinstance(ann, dict):
        return None
    if ann.get("node_type") == "Name":
        name = ann.get("id")
    elif ann.get("node_type") == "Constant" and isinstance(ann.get("value"), str):
        name = ann["value"]
    else:
        return None
    if name in _ALIAS_LIST_ANNS:
        return "list"
    if name in _ALIAS_DICT_ANNS:
        return "dict"
    if name in _ALIAS_SET_ANNS:
        return "set"
    if name in class_names:
        return "obj"
    if name in _ALIAS_SCALAR_ANNS:
        return "scalar"
    return None


def _alias_int(node):
    """The value of an integer literal, or None."""
    if isinstance(node, dict) and node.get("node_type") == "Constant":
        value = node.get("value")
        if isinstance(value, int) and not isinstance(value, bool):
            return value
    return None


def _alias_shift(node):
    """`(name, offset)` for `i`, `i + 2` and `i - 1`, or None."""
    if not isinstance(node, dict):
        return None
    if node.get("node_type") == "Name" and isinstance(node.get("id"), str):
        return node["id"], 0
    if node.get("node_type") == "BinOp" and node.get("op") in ("add", "sub"):
        left, step = node.get("left"), _alias_int(node.get("right"))
        if step is not None and isinstance(left, dict) and left.get("node_type") == "Name":
            if isinstance(left.get("id"), str):
                return left["id"], step if node["op"] == "add" else -step
    return None


def _alias_key(node, versions):
    """A subscript as `(kind, value, text)`. Constants, and `i`, `i + 1`, `i - 1` of a name that was not
    rebound in between (`versions` counts the rebinds of each name), can be told apart; any other subscript
    could be any element."""
    if isinstance(node, dict):
        node_type = node.get("node_type")
        value = node.get("value")
        if node_type == "Constant" and isinstance(value, (int, str)) and not isinstance(value, bool):
            return ("c", (type(value).__name__, value), json.dumps(value, ensure_ascii=False))
        if node_type == "UnaryOp" and node.get("op") == "neg" and _alias_int(node.get("operand")) is not None:
            number = -_alias_int(node.get("operand"))
            return ("c", ("int", number), str(number))
        shifted = _alias_shift(node)
        if shifted is not None:
            name, offset = shifted
            text = name if offset == 0 else f"{name}{offset:+d}"
            return ("v", (name, offset, versions.get(name, 0)), text)
    return _ALIAS_ELEM_KEY


def _alias_keys_differ(a, b, heads=None):
    """Whether two keys are provably different slots: constants that cannot address one slot, attributes
    with different names, or one unchanged name at two different non-negative offsets. An earlier-pass key
    `("e", (name, offset, loop))` of a `range` loop's variable differs from the key of the same name and
    offset at the version that loop's head binds now (`heads`, see `_AliasScope.retire_passes`): no two
    passes of such a loop get one number, and none is negative."""
    if a[0] != b[0]:
        if {a[0], b[0]} == {"e", "v"}:
            earlier, now = (a, b) if a[0] == "e" else (b, a)
            name, offset, loop = earlier[1]
            head = (heads or {}).get(loop)
            return (
                head is not None and bool(head[1]) and head[0] == name and now[1][0] == name
                and now[1][1] == offset and offset >= 0 and now[1][2] == head[1][-1]
            )
        return False
    if a[0] == "a":
        return a[1] != b[1]
    if a[0] == "c":
        (kind_a, x), (kind_b, y) = a[1], b[1]
        if kind_a != kind_b:
            return True
        # a negative index counts from the end, so it may meet a non-negative one
        return x != y and (kind_a != "int" or (x < 0) == (y < 0))
    if a[0] == "v":
        # a negative offset counts from the end (`rows[i - 1]` is `rows[-1]` at `i = 0`), so it may meet any slot
        return (
            a[1][0] == b[1][0] and a[1][2] == b[1][2] and a[1][1] != b[1][1]
            and a[1][1] >= 0 and b[1][1] >= 0
        )
    return False


def _alias_prefix(shorter, longer, heads=None):
    """Whether a name at path `shorter` could hold `longer`, or an object that contains it."""
    return len(shorter) <= len(longer) and not any(
        _alias_keys_differ(a, b, heads) for a, b in zip(shorter, longer)
    )


def _alias_path_text(keys):
    return "".join(f".{k[2]}" if k[0] == "a" else f"[{k[2]}]" for k in keys)


def _alias_chain(node, versions=None):
    """`(root name, keys)` for `x`, `x[i]` and `x.f[j]`, or None when the expression is not such a chain."""
    keys = []
    versions = versions or {}
    while isinstance(node, dict):
        node_type = node.get("node_type")
        if node_type == "Subscript":
            keys.append(_alias_key(node.get("slice"), versions))
        elif node_type == "Attribute":
            keys.append(("a", node.get("attr"), str(node.get("attr"))))
        elif node_type == "Name":
            name = node.get("id")
            return (name, tuple(reversed(keys))) if isinstance(name, str) else None
        else:
            return None
        node = node.get("value")
    return None


def _alias_text(node):
    chain = _alias_chain(node)
    return "..." if chain is None else chain[0] + _alias_path_text(chain[1])


def _alias_is_name(node, name):
    """Whether an expression is the bare name `name`."""
    return isinstance(node, dict) and node.get("node_type") == "Name" and node.get("id") == name


def _alias_has_slice(node):
    """Whether a chain such as `xs[1:]` or `grid[0][:2]` takes a slice, which builds a new container."""
    while isinstance(node, dict) and node.get("node_type") in ("Subscript", "Attribute"):
        index = node.get("slice") if node.get("node_type") == "Subscript" else None
        if isinstance(index, dict) and index.get("node_type") == "Slice":
            return True
        node = node.get("value")
    return False


def _alias_is_singleton(node):
    """Whether an expression is the literal None, True or False, which `is` compares exactly."""
    return (
        isinstance(node, dict) and node.get("node_type") == "Constant"
        and (node.get("value") is None or node.get("value") is True or node.get("value") is False)
        and node.get("python_literal_kind") != "ellipsis"
    )


def _alias_is_type_call(node):
    """Whether an expression is `type(...)`: type objects are unique, so `is` on them is `==`."""
    func = node.get("func") if isinstance(node, dict) and node.get("node_type") == "Call" else None
    return isinstance(func, dict) and func.get("node_type") == "Name" and func.get("id") == "type"


def _alias_id_call(stmts):
    """The first call of the builtin `id` in the program's statements, or None. A program that binds the
    name `id` itself is left alone."""
    first = None
    for stmt in stmts:
        if not isinstance(stmt, dict) or stmt.get("_library") or stmt.get("_foreign"):
            continue
        for node in _walk_json_nodes(stmt):
            if not isinstance(node, dict):
                continue
            node_type = node.get("node_type")
            if node_type == "Call":
                func = node.get("func")
                is_id = isinstance(func, dict) and func.get("node_type") == "Name" and func.get("id") == "id"
                if is_id and first is None:
                    first = node
            elif node_type == "arg" and node.get("arg") == "id":
                return None
            elif node_type in ("FunctionDef", "AsyncFunctionDef", "ClassDef") and node.get("name") == "id":
                return None
            elif node_type in ("Assign", "AnnAssign", "AugAssign", "For") and "id" in _stmt_bound_names(node):
                return None
            elif node_type in ("Import", "ImportFrom"):
                for alias in node.get("names") or []:
                    if isinstance(alias, dict) and _imported_alias_name(alias) == "id":
                        return None
    return first


def _alias_name_reads(node, out):
    """Every name under `node`. A lambda body is skipped: it runs later, and `_alias_captured` covers it."""
    if isinstance(node, list):
        for item in node:
            _alias_name_reads(item, out)
    elif isinstance(node, dict):
        node_type = node.get("node_type")
        if node_type == "Name":
            if isinstance(node.get("id"), str):
                out.add(node["id"])
        elif node_type != "Lambda":
            for key, value in node.items():
                # a node's `_` keys are annotations; a plain map, such as a call's keywords, is all values
                if node_type is None or not key.startswith("_"):
                    _alias_name_reads(value, out)


def _alias_target_reads(target, out):
    """The names a store target reads: none for a bare name, the root and the indexes otherwise."""
    if isinstance(target, dict):
        node_type = target.get("node_type")
        if node_type in ("Tuple", "List"):
            for elt in target.get("elts") or []:
                _alias_target_reads(elt, out)
        elif node_type == "Starred":
            _alias_target_reads(target.get("value"), out)
        elif node_type != "Name":
            _alias_name_reads(target, out)


def _alias_header_reads(stmt):
    """The names a statement's own expressions read, not the statements nested in it. Assigning to a bare
    name is not a read."""
    node_type = stmt.get("node_type")
    out = set()
    for key, value in stmt.items():
        if key in _ALIAS_BLOCK_KEYS or key.startswith("_") or not isinstance(value, (dict, list)):
            continue
        if key in ("target", "targets") and node_type in ("Assign", "AnnAssign", "For", "Delete"):
            for target in value if isinstance(value, list) else [value]:
                _alias_target_reads(target, out)
        else:
            _alias_name_reads(value, out)
    return out


def _alias_slot_uses(node, name, chains):
    """Whether every use of `name` under `node` is the root of a subscript chain `name[k1]...[kn]` that takes no
    slice, with no other use of `name` in the indexes. The index nodes of each such chain, `k1` first, are
    added to `chains`. A walrus, and a lambda or comprehension that uses `name`, count as other uses: they can
    rebind a name or read any slot."""
    if isinstance(node, list):
        return all(_alias_slot_uses(item, name, chains) for item in node)
    if not isinstance(node, dict):
        return True
    node_type = node.get("node_type")
    if node_type == "Name":
        return node.get("id") != name
    if node_type == "NamedExpr":
        return False
    if node_type == "Lambda" or node_type in _ALIAS_COMPS:
        return not any(
            isinstance(n, dict) and n.get("node_type") == "Name" and n.get("id") == name
            for n in _walk_json_nodes(node)
        )
    if node_type == "Subscript":
        indexes, root = [], node
        while isinstance(root, dict) and root.get("node_type") == "Subscript":
            indexes.append(root.get("slice"))
            root = root.get("value")
        if _alias_is_name(root, name):
            if any(isinstance(k, dict) and k.get("node_type") == "Slice" for k in indexes):
                return False
            chains.append(indexes[::-1])
            return all(_alias_slot_uses(k, name, chains) for k in indexes)
    return all(
        _alias_slot_uses(value, name, chains)
        for key, value in node.items()
        if node_type is None or not key.startswith("_")
    )


def _alias_inert(node):
    """Whether an expression builds only constants and containers of them, so no name, call or subscript
    can put an object that exists elsewhere inside it."""
    if not isinstance(node, dict):
        return False
    node_type = node.get("node_type")
    if node_type == "Constant":
        return True
    if node_type == "UnaryOp":
        return _alias_inert(node.get("operand"))
    if node_type in ("List", "Tuple", "Set"):
        return all(_alias_inert(e) for e in node.get("elts") or [])
    if node_type == "Dict":
        return all(
            isinstance(e, dict) and _alias_inert(e.get("key")) and _alias_inert(e.get("value"))
            for e in node.get("entries") or []
        )
    return False


def _alias_distinct_display(node):
    """Whether an expression is a list display whose elements are all displays of constants: new objects, no
    two of them one object, and none holding an object that exists elsewhere. Its slots then name pairwise
    distinct objects. A name, subscript, attribute or call as an element, and a comprehension, which can
    produce or hold shared objects, make the answer no."""
    if not (isinstance(node, dict) and node.get("node_type") == "List"):
        return False
    return all(
        isinstance(e, dict) and e.get("node_type") in ("List", "Tuple", "Set", "Dict") and _alias_inert(e)
        for e in node.get("elts") or []
    )


_ALIAS_SCOPE_NODES = ("FunctionDef", "AsyncFunctionDef", "Lambda", "ClassDef")


def _alias_rebinds(nodes, name):
    """Whether anything under `nodes`, nested functions, lambdas, comprehensions and classes included, can
    bind or delete `name`: an assignment, augmented assignment, `del`, `for`, `with ... as`, walrus or
    comprehension target, an `except ... as`, an import, a `def`, `class` or parameter of that name, or a
    `global` or `nonlocal` declaration of it."""
    for node in _walk_json_nodes(nodes):
        if not isinstance(node, dict):
            continue
        found = set()
        for key in ("target", "targets", "optional_vars"):
            value = node.get(key)
            for target in value if isinstance(value, list) else [value]:
                _alias_target_names(target, found)
        if name in found:
            return True
        if any(node.get(key) == name for key in ("name", "arg", "asname", "rest")):
            return True
        names = node.get("names")
        if isinstance(names, list) and any(item == name for item in names):
            return True
    return False


def _alias_len_name(node):
    """The `Name` node `n` of the call `len(n)`, or None."""
    if not (isinstance(node, dict) and node.get("node_type") == "Call" and not node.get("keywords")):
        return None
    func, args = node.get("func"), node.get("args") or []
    if (
        isinstance(func, dict) and func.get("node_type") == "Name" and func.get("id") == "len"
        and len(args) == 1 and isinstance(args[0], dict) and args[0].get("node_type") == "Name"
    ):
        return args[0]
    return None


def _alias_range_len_name(arg):
    """The `Name` node `n` of a `range` argument written `len(n)`, `len(n) + k` or `len(n) - k` with `k` a
    non-negative integer literal, or None."""
    found = _alias_len_name(arg)
    if found is None and isinstance(arg, dict) and arg.get("node_type") == "BinOp" and arg.get("op") in ("add", "sub"):
        step = _alias_int(arg.get("right"))
        if step is not None and step >= 0:
            found = _alias_len_name(arg.get("left"))
    return found


def _alias_slot_binding(stmt, var):
    """The `Name` node `rows` of the statement `log = rows[var]`, a plain assignment to one name of one slot
    named by the name `var` (no slice), or None."""
    if not (isinstance(stmt, dict) and stmt.get("node_type") == "Assign" and "targets" not in stmt):
        return None
    target, value = stmt.get("target"), stmt.get("value")
    if not (isinstance(target, dict) and target.get("node_type") == "Name"):
        return None
    if not (isinstance(value, dict) and value.get("node_type") == "Subscript"):
        return None
    root, index = value.get("value"), value.get("slice")
    if (
        isinstance(root, dict) and root.get("node_type") == "Name"
        and isinstance(index, dict) and index.get("node_type") == "Name" and index.get("id") == var
    ):
        return root
    return None


def _alias_closed_lists(body, excluded, len_free):
    """The names of lists that the rest of the scope uses in no way that could reach a slot's object. A list
    name is closed when every occurrence of it in `body`, nested functions, lambdas, comprehensions and
    classes included, is one of exactly these:

    (a) its one binding, `rows = [[...], [...]]`, a list display whose elements are displays of constants
        (`_alias_distinct_display`);
    (b) `len(rows)`, `len(rows) + k` or `len(rows) - k` (`k` a non-negative integer literal) as an argument
        in the head of a `for` over the `range` builtin (`len_free`: `len` is the builtin);
    (c) `rows` in `log = rows[i]`, a direct statement of the body of a `for i in range(...)` loop.

    A name that is a parameter of the scope (`excluded`), is declared global or nonlocal, is bound a second
    time or in any other way, or appears in any other place (an argument, a keyword, a return, a display, a
    comprehension, a comparison, an index other than (c), a store target, a method call, an f-string, a read
    after the loop, a nested function) is not closed. The only way to reach an object in a slot of a closed
    list is then a name bound by (c), which the walk follows, so no holder, call result, comprehension,
    keyword, comparison method or mutating call can reach or change a slot that the walk does not see.

    Two more conditions keep a change that the walk does not record from ever being read:

    (d) the scope has exactly one counted loop over the name, so one `len(rows)` head and no second loop;
    (e) that loop is not inside another `for`, `while` or comprehension of the scope.

    The loop then runs once, and after it nothing reads `rows` (any other occurrence opens the name). Within
    the loop, slot `j`'s object is reachable only through the (c) name of pass `j`, so a change made through
    that name in a way the walk misses (`log += [7] * 2`, a mutating call in a comprehension, a callee given
    the name by keyword) can never be seen through `rows`. A (c) statement counts only in the loop whose
    head names the same list. A map with no `node_type`, such as a call's keywords, is scanned through all
    its values, whatever the key."""
    firsts = {}

    def typed(node):
        """The node's type, or None for a plain map. A call's keywords map is keyed by argument name, so a
        keyword named `node_type` holds a node, not a string."""
        node_type = node.get("node_type")
        return node_type if isinstance(node_type, str) else None

    def find(node):
        if isinstance(node, list):
            for item in node:
                find(item)
            return
        if not isinstance(node, dict):
            return
        node_type = typed(node)
        if node_type in _ALIAS_SCOPE_NODES or node_type in _ALIAS_COMPS:
            return
        if node_type == "Assign" and "targets" not in node:
            target = node.get("target")
            if (
                isinstance(target, dict) and target.get("node_type") == "Name"
                and isinstance(target.get("id"), str) and _alias_distinct_display(node.get("value"))
            ):
                firsts.setdefault(target["id"], []).append(target)
        for key, value in node.items():
            if isinstance(value, (dict, list)) and (node_type is None or not key.startswith("_")):
                find(value)

    find(body)
    cands = {name for name, targets in firsts.items() if len(targets) == 1 and name not in excluded}
    ok = {id(firsts[name][0]) for name in cands}
    bad = set()
    loops = {}

    def scan(node, nested, depth):
        if isinstance(node, list):
            for item in node:
                scan(item, nested, depth)
            return
        if not isinstance(node, dict):
            return
        node_type = typed(node)
        if node_type == "Name":
            if node.get("id") in cands and id(node) not in ok:
                bad.add(node["id"])
            return
        for key in ("name", "arg", "asname", "rest"):
            if isinstance(node.get(key), str) and node[key] in cands:
                bad.add(node[key])
        names = node.get("names")
        if isinstance(names, list):
            bad.update(item for item in names if isinstance(item, str) and item in cands)
        if node_type == "For" and not nested:
            head, target = node.get("iter"), node.get("target")
            if (
                isinstance(head, dict) and head.get("node_type") == "Range" and not head.get("keywords")
                and isinstance(target, dict) and target.get("node_type") == "Name"
            ):
                counted = set()
                if len_free:
                    for arg in head.get("args") or []:
                        found = _alias_range_len_name(arg)
                        if found is not None:
                            ok.add(id(found))
                            counted.add(found.get("id"))
                            loops[found.get("id")] = loops.get(found.get("id"), 0) + 1
                            if depth:
                                bad.add(found.get("id"))
                for stmt in node.get("body") or []:
                    found = _alias_slot_binding(stmt, target.get("id"))
                    if found is not None and found.get("id") in counted:
                        ok.add(id(found))
        inner = nested or node_type in _ALIAS_SCOPE_NODES or node_type in _ALIAS_COMPS
        deeper = depth + (1 if node_type in ("For", "AsyncFor", "While") or node_type in _ALIAS_COMPS else 0)
        for key, value in node.items():
            if isinstance(value, (dict, list)) and (node_type is None or not key.startswith("_")):
                scan(value, inner, deeper)

    scan(body, False, 0)
    return frozenset(name for name in cands - bad if loops.get(name) == 1)


_ALIAS_READ_ONLY_METHODS = frozenset({"count", "index", "copy"})


def _alias_escapes(node, name, len_ok=True):
    """Whether the bare name `name` is used anywhere under `node` other than as the root of a subscript chain
    (`name[k]`, which names a slot, not the container), a direct operand of a comparison or of `not`, the
    test of a conditional expression, the receiver of `count`, `index` or `copy`, or the one argument of
    the builtin `len` (`len_ok`). Any other use can hand the container itself to code that stores it."""
    if isinstance(node, list):
        return any(_alias_escapes(item, name, len_ok) for item in node)
    if not isinstance(node, dict):
        return False
    node_type = node.get("node_type")
    if node_type == "Name":
        return node.get("id") == name
    if node_type == "Subscript":
        root = node
        while isinstance(root, dict) and root.get("node_type") == "Subscript":
            if _alias_escapes(root.get("slice"), name, len_ok):
                return True
            root = root.get("value")
        return False if _alias_is_name(root, name) else _alias_escapes(root, name, len_ok)
    parts = [(key, value) for key, value in node.items() if node_type is None or not key.startswith("_")]
    quiet = None
    if node_type == "Compare":
        quiet = ("left", "right")
    elif node_type == "UnaryOp" and node.get("op") == "not":
        quiet = ("operand",)
    elif node_type == "IfExp":
        quiet = ("test",)
    elif node_type == "comprehension":
        quiet = ("iter",)
    elif node_type == "Call":
        func, args = node.get("func"), node.get("args") or []
        if (
            len_ok and isinstance(func, dict) and func.get("node_type") == "Name" and func.get("id") == "len"
            and len(args) == 1 and _alias_is_name(args[0], name) and not node.get("keywords")
        ):
            return False
        if (
            isinstance(func, dict) and func.get("node_type") == "Attribute"
            and func.get("attr") in _ALIAS_READ_ONLY_METHODS and _alias_is_name(func.get("value"), name)
        ):
            parts = [(key, value) for key, value in parts if key != "func"]
    return any(
        _alias_escapes(value, name, len_ok)
        for key, value in parts
        if not (quiet is not None and key in quiet and _alias_is_name(value, name))
    )


def _alias_store_roots(stmt):
    """The root names of the subscript and attribute chains a statement's own expressions store into or delete:
    the targets of assignments, `del`, `for` and `with` statements, and of the comprehensions and
    walruses in them."""
    roots = set()

    def targets(node):
        if isinstance(node, list):
            for item in node:
                targets(item)
        elif isinstance(node, dict):
            node_type = node.get("node_type")
            if node_type in ("Tuple", "List"):
                targets(node.get("elts"))
            elif node_type == "Starred":
                targets(node.get("value"))
            elif node_type in ("Subscript", "Attribute"):
                root = _target_root_name(node)
                if root is not None:
                    roots.add(root)

    def visit(node):
        for sub in _walk_json_nodes(node):
            for key in ("target", "targets", "optional_vars"):
                targets(sub.get(key))

    for key, value in stmt.items():
        if key in _ALIAS_BLOCK_KEYS or key.startswith("_") or not isinstance(value, (dict, list)):
            continue
        if key in ("target", "targets", "optional_vars"):
            targets(value)
        visit(value)
    return roots


def _alias_exprs(stmt):
    """The expressions a statement itself evaluates, not the statements nested in it."""
    return [
        value
        for key, value in stmt.items()
        if key not in _ALIAS_BLOCK_KEYS and not key.startswith("_") and isinstance(value, (dict, list))
    ]


def _alias_target_names(target, out):
    if isinstance(target, dict):
        node_type = target.get("node_type")
        if node_type == "Name":
            if isinstance(target.get("id"), str):
                out.add(target["id"])
        elif node_type in ("Tuple", "List"):
            for elt in target.get("elts") or []:
                _alias_target_names(elt, out)
        elif node_type == "Starred":
            _alias_target_names(target.get("value"), out)


def _alias_scope_names(stmts):
    """`(bound, declared)`: the names `stmts` bind in their own scope, and the names they declare global or
    nonlocal. Nested functions and classes are other scopes."""
    bound, declared = set(), set()
    stack = list(stmts)
    while stack:
        node = stack.pop()
        if isinstance(node, list):
            stack.extend(node)
            continue
        if not isinstance(node, dict):
            continue
        node_type = node.get("node_type")
        if node_type in ("FunctionDef", "AsyncFunctionDef", "ClassDef"):
            if isinstance(node.get("name"), str):
                bound.add(node["name"])
            continue
        if node_type == "Lambda":
            continue
        if node_type in ("Global", "Nonlocal"):
            declared.update(n for n in node.get("names") or [] if isinstance(n, str))
        elif node_type in ("Assign", "AnnAssign", "AugAssign", "For", "NamedExpr"):
            _alias_target_names(node.get("target"), bound)
            for target in node.get("targets") or []:
                _alias_target_names(target, bound)
        elif node_type == "withitem":
            _alias_target_names(node.get("optional_vars"), bound)
        elif node_type == "ExceptHandler" and isinstance(node.get("name"), str):
            bound.add(node["name"])
        elif node_type in ("Import", "ImportFrom"):
            for alias in node.get("names") or []:
                name = _imported_alias_name(alias) if isinstance(alias, dict) else None
                if name:
                    bound.add(name)
        elif node_type in ("MatchAs", "MatchStar") and isinstance(node.get("name"), str):
            bound.add(node["name"])
        elif node_type == "MatchMapping" and isinstance(node.get("rest"), str):
            bound.add(node["rest"])
        stack.extend(v for v in node.values() if isinstance(v, (dict, list)))
    return bound, declared


def _alias_captured(stmts):
    """The names that functions and lambdas nested in `stmts` take from the scope. Such a function can run
    at any later point, so those names count as read for the rest of the scope."""
    names = set()
    for node in _walk_json_nodes(stmts):
        if not isinstance(node, dict):
            continue
        node_type = node.get("node_type")
        if node_type not in ("FunctionDef", "AsyncFunctionDef", "Lambda"):
            continue
        used = {
            n["id"]
            for n in _walk_json_nodes(node)
            if isinstance(n, dict) and n.get("node_type") == "Name" and isinstance(n.get("id"), str)
        }
        own, declared = _alias_scope_names([] if node_type == "Lambda" else node.get("body") or [])
        names |= used - ((own | _function_arg_names(node)) - declared)
    return names


def _alias_unpack(target, value):
    """The `(target, value)` pairs of `a, b = x, y`, or None when the assignment is not that plain."""
    kinds = ("Tuple", "List")
    if not (
        isinstance(target, dict) and isinstance(value, dict)
        and target.get("node_type") in kinds and value.get("node_type") in kinds
    ):
        return None
    targets, values = target.get("elts") or [], value.get("elts") or []
    if len(targets) != len(values) or any(
        isinstance(e, dict) and e.get("node_type") == "Starred" for e in targets + values
    ):
        return None
    return list(zip(targets, values))


def _threaded_call_effect(call, name, as_statement):
    """What a call of a threaded top-level function does to the variable `name` in the loop generator's eyes,
    once closure conversion has turned the call into an assignment (`threadedTargetsFor`,
    `threadedReboundNames` and `markThreadRebound` in PastaLean/PyGens/Transform/ClosureConvert.lean, read by
    `bodyMutatesElemWith` and `bodyReboundsName` in ControlFlow.lean): "change" when the call changes `name`
    in place, "rebind" when it binds `name` afresh, None otherwise and for a call that threads nothing.

    The assignment is marked `_thread_rebound` with the plain-name arguments at the threaded positions whose
    parameter the callee changes in place (`_threaded_inplace`), and it changes each of them. A call made as a
    statement (`as_statement`) of a callee that has no value and threads one parameter becomes `arg = f(...)`
    alone: a change of `name` when `arg` is a subscript or attribute rooted at `name`, a rebind of `name` when
    `arg` is `name` itself and was not marked."""
    positions = call.get("_threaded_positions")
    if not isinstance(positions, list) or not positions:
        return None
    args = call.get("args") or []
    params = call.get("_threaded_origparams") or []
    inplace = call.get("_threaded_inplace") or []
    for pos in positions:
        if (
            isinstance(pos, int) and pos < len(args) and pos < len(params) and params[pos] in inplace
            and _alias_is_name(args[pos], name)
        ):
            return "change"
    if as_statement and len(positions) == 1 and not call.get("_threaded_has_value"):
        pos = positions[0]
        arg = args[pos] if isinstance(pos, int) and pos < len(args) else None
        if _alias_is_name(arg, name):
            return "rebind"
        if _node_type(arg) in ("Subscript", "Attribute") and _target_root_name(arg) == name:
            return "change"
    return None


def _alias_writes_back(s):
    """Whether the loop generator stores the in-place changes of the variable of the `for` statement `s`
    back into the list it iterates. The generator decides that from the loop's own statements, and this
    repeats its test (`forElemWriteback?` in PastaLean/PyGens/UseCases/ControlFlow.lean, with the
    predicates it calls): `for x in C` over two names, whose body changes `x` through a store into it,
    `+=` on it, one of `_MUTATING_METHODS` called on it or a call of a threaded function that changes it
    (`_threaded_call_effect`), never rebinds `x` with `x = ...` or such a call, holds no `break` or
    `continue` at any depth, and does not grow `C` with `C.append`, `C.extend` or `C += ...`.
    A `break` that closure conversion adds later, into a `while` whose test calls a nested function that
    threads state, is not seen here."""
    target, iterable = s.get("target"), s.get("iter")
    if not all(isinstance(n, dict) and n.get("node_type") == "Name" for n in (target, iterable)):
        return False
    name, seq = target.get("id"), iterable.get("id")
    mutates = False
    nodes = list(_walk_json_nodes(s.get("body") or []))
    statement_calls = {
        id(node["value"]) for node in nodes
        if node.get("node_type") == "Expr" and isinstance(node.get("value"), dict)
    }
    for node in nodes:
        node_type = node.get("node_type")
        stored = node.get("target") if isinstance(node.get("target"), dict) else {}
        func = node.get("func") if node_type == "Call" and isinstance(node.get("func"), dict) else {}
        receiver = func.get("value") if func.get("node_type") == "Attribute" else None
        receiver_id = receiver.get("id") if isinstance(receiver, dict) else None
        if node_type in ("Break", "Continue"):
            return False
        if node_type == "Assign" and stored.get("node_type") == "Name" and stored.get("id") == name:
            return False  # `x = ...` rebinds the variable
        if node_type == "Call":
            effect = _threaded_call_effect(node, name, id(node) in statement_calls)
            if effect == "rebind":
                return False  # `f(x)` becomes `x = f(x)`, which hands back a copy
            if effect == "change":
                mutates = True
                continue
        if node_type == "AugAssign" and stored.get("id") == seq:
            return False  # `C += ...` grows the list
        if receiver_id == seq and func.get("attr") in ("append", "extend"):
            return False  # so do `C.append` and `C.extend`
        if node_type == "Assign" and stored.get("node_type") in ("Subscript", "Attribute"):
            mutates = mutates or _target_root_name(stored) == name
        elif node_type == "AugAssign":
            mutates = mutates or _target_root_name(stored) == name
        elif receiver_id == name and func.get("attr") in _MUTATING_METHODS:
            mutates = True
    return mutates


def _alias_has_is(stmts):
    """Whether `stmts` compare anything but None, True, False and type objects with `is` or `is not`."""
    return any(
        node.get("node_type") == "Compare" and node.get("op") in ("is", "isnot")
        and not any(
            _alias_is_singleton(n) or _alias_is_type_call(n) for n in (node.get("left"), node.get("right"))
        )
        for node in _walk_json_nodes(stmts)
    )


class _AliasState:
    """What holds at one program point: the location each name denotes, the names whose value is out of
    date and why, and the variables of `for` loops over a name, with whether their loop writes their
    in-place changes back. A `dead` state is one the code after a `return`, `raise`, `break` or
    `continue` is never reached in."""

    __slots__ = ("env", "stale", "wb", "dead")

    def __init__(self, env=None, stale=None, wb=None, dead=False):
        self.env = {} if env is None else env
        self.stale = {} if stale is None else stale
        self.wb = {} if wb is None else wb
        self.dead = dead

    def copy(self, dead=None):
        return _AliasState(
            dict(self.env), dict(self.stale), dict(self.wb), self.dead if dead is None else dead
        )


def _alias_regions_join(a, b):
    """Two sets of regions (paths) as one. A region absorbs every region inside it, and a set that grows past
    `_ALIAS_REGION_CAP` is cut back to the one region all its paths share, so a loop that adds a new region
    on every pass still settles."""
    paths = a | b
    paths = frozenset(p for p in paths if not any(q != p and p[:len(q)] == q for q in paths))
    if len(paths) <= _ALIAS_REGION_CAP:
        return paths
    common = []
    for keys in zip(*paths):
        if any(key != keys[0] for key in keys):
            break
        common.append(keys[0])
    return frozenset({tuple(common)})


def _alias_src_join(a, b):
    """Two accounts of why one name is out of date, as one: every writer, and the regions the writes fall
    in. An account is `(writers, base, regions)`, the regions a set of paths; a base of None means the writes
    may be anywhere."""
    if a == b:
        return a
    writers = a[0] | b[0]
    if a[1] is None or a[1] != b[1]:
        return (writers, None, frozenset())
    return (writers, a[1], _alias_regions_join(a[2], b[2]))


def _alias_stale_union(stales):
    """The out-of-date names of several maps: a name out of date in any of them is, for every reason it is
    in each. The first map's message is kept."""
    out = {}
    for stale in stales:
        for name, info in stale.items():
            old = out.get(name)
            if old is None:
                out[name] = info
            elif _alias_src_join(old["src"], info["src"]) != old["src"]:
                out[name] = dict(old, src=_alias_src_join(old["src"], info["src"]))
    return out


def _alias_merge(states):
    """The facts that hold after any one of `states`: a name keeps its location only where they all agree,
    and a name that is out of date on one path stays out of date. A state that cannot reach this point
    does not count."""
    live = [s for s in states if not s.dead]
    if not live:
        return states[0].copy(dead=True)
    first = live[0]
    env = {n: loc for n, loc in first.env.items() if all(s.env.get(n) == loc for s in live[1:])}
    stale = _alias_stale_union([s.stale for s in live])
    wb = {
        n: w for n, w in first.wb.items()
        if env.get(n) == w[2] and all(s.wb.get(n) == w for s in live[1:])
    }
    return _AliasState(env, stale, wb)


def _alias_rekey(state, rekey):
    """Give each key in the regions of `state`'s out-of-date names the form `rekey(key)` returns."""
    for name, info in list(state.stale.items()):
        writers, base, regions = info["src"]
        moved = frozenset(tuple(rekey(key) for key in path) for path in regions)
        if moved != regions:
            state.stale[name] = dict(info, src=(writers, base, moved))


class _AliasScope:
    """One function body, or the module's top-level statements, walked in statement order.

    A location is `(base, path)`: `base` stands for a container and `path` for the keys that lead to an
    element inside it, so `row = grid[0]` puts `row` at `(base of grid, (0,))`. Names at one location are
    one Python object. Bases of one class share their elements but not their top level, as `xs` and
    `xs[:]` do. A write through one name leaves every other name that sees the object out of date, and
    reading such a name is the error."""

    def __init__(
        self, heap, class_names, module_names, captured, bound, declared,
        top_fors=frozenset(), closed=frozenset(),
    ):
        self.heap = heap
        self.closed = closed        # names of lists used in no way that could reach a slot's object
        self.class_names = class_names
        self.module_names = module_names
        self.captured = captured
        self.bound = bound
        self.declared = declared
        self.top_fors = top_fors    # ids of the module's top-level `for` statements
        self.state = _AliasState()
        self.flavor = {}    # base -> "list", "dict", "set", "tuple", "obj", "scalar" or None
        self.esc = {}       # base -> the name through which code outside this scope sees the container
        self.born = set()   # bases built here as new objects, so no two of them are one object
        self.params = set() # bases of parameters: objects that exist before the scope runs
        self.cls = {}       # base -> its element-sharing class; one entry per base made
        self.copy_of = {}   # base -> the base it is a shallow copy of
        self.part_of = {}   # base of a copy of a container held inside another -> the copied expression
        self.versions = {}  # name -> how often it was bound, so `grid[i]` and `grid[i - 1]` can be told apart
        self.jumps = []     # per enclosing loop: the states its `break` and `continue` statements leave in
        self.trying = []    # per enclosing `try` body: the out-of-date names before each statement in it
        self.free = {}      # name from outside the scope -> its base
        self.is_seen = {}   # id of an `is` comparison -> (node, the answers reached for it)
        self.depth = 0      # how deeply loops nest here
        self.passes = []    # per enclosing loop: the number of the pass being walked
        self.iterated = {}  # id of a `for` statement -> (location it iterates, whether it writes back)
        self.heads = {}     # id of a `range` loop being walked -> (its variable, the versions its head bound)
        self.distinct = set()  # bases of lists whose slots are known to hold pairwise distinct new objects

    # ---- locations

    def new_base(self, flavor=None, esc=None):
        base = len(self.cls)
        self.cls[base] = base
        self.flavor[base] = flavor
        if esc is not None:
            self.esc[base] = esc
        elif flavor in ("list", "dict", "set", "obj"):
            self.born.add(base)
        return base

    def fresh(self, flavor):
        return (self.new_base(flavor), ())

    def lookup(self, name):
        """Where `name` points, or None when it is not tracked. A name from outside the scope is a container
        that code outside also sees, so it starts out as one that escapes."""
        if not isinstance(name, str):
            return None
        loc = self.state.env.get(name)
        if (
            loc is None and name not in self.bound and name not in self.module_names
            and name not in self.declared
        ):
            base = self.free.get(name)
            if base is None:
                base = self.free[name] = self.new_base(None, name)
            loc = self.state.env[name] = (base, ())
        return loc

    def flavor_of(self, node):
        """The flavor of the container a bare name holds, or None."""
        if isinstance(node, dict) and node.get("node_type") == "Name":
            loc = self.lookup(node.get("id"))
            if loc is not None and not loc[1]:
                return self.flavor.get(loc[0])
        return None

    def chain_loc(self, node):
        """The location of `x`, `x[i]` or `x.f` without building anything, or None when the expression is not
        such a chain or takes a slice, which makes a new container."""
        chain = None if _alias_has_slice(node) else _alias_chain(node, self.versions)
        loc = self.lookup(chain[0]) if chain else None
        return None if loc is None else (loc[0], loc[1] + chain[1])

    def copy_loc(self, source, flavor):
        """A new container that shares its elements with the container `source` names."""
        loc = self.chain_loc(source)
        if loc is None:
            return self.fresh(flavor)
        held = None if loc[1] else self.flavor.get(loc[0])
        if held is not None and (held == "dict") != (flavor == "dict"):
            # `list(d)` holds the keys of `d`, and `dict(pairs)` builds new values: no elements are shared
            return self.fresh(flavor)
        base = self.new_base(flavor)
        if loc[1]:
            # a copy of a container that sits inside another one shares that container's elements
            self.part_of[base] = _alias_text(source)
        else:
            self.cls[base] = self.cls[loc[0]]
            self.copy_of[base] = loc[0]
            if loc[0] in self.part_of:
                self.part_of[base] = self.part_of[loc[0]]
        return (base, ())

    def eval_loc(self, node):
        """The location of the object an expression yields, or None when it is not tracked."""
        if not isinstance(node, dict):
            return None
        node_type = node.get("node_type")
        if node_type == "Name":
            return self.lookup(node.get("id"))
        if node_type == "Subscript":
            index = node.get("slice")
            if isinstance(index, dict) and index.get("node_type") == "Slice":
                return self.copy_loc(node.get("value"), self.flavor_of(node.get("value")))
            loc = self.eval_loc(node.get("value"))
            return None if loc is None else (loc[0], loc[1] + (_alias_key(index, self.versions),))
        # a name bound from an attribute is not followed: a store into the attribute, also one made inside
        # a method, puts another object there while the name still holds the old one
        if node_type in ("List", "ListComp"):
            loc = self.fresh("list")
            if _alias_distinct_display(node):
                self.distinct.add(loc[0])
            return loc
        if node_type in ("Dict", "DictComp"):
            return self.fresh("dict")
        if node_type in ("Set", "SetComp"):
            return self.fresh("set")
        if node_type == "Call":
            return self.call_loc(node)
        return None

    def call_loc(self, node):
        func = node.get("func")
        args = node.get("args") or []
        if node.get("_class_ctor") is not None:
            return self.fresh("obj")
        if not isinstance(func, dict):
            return None
        if func.get("node_type") == "Name":
            name = func.get("id")
            flavor = _ALIAS_COPY_CALLS.get(name)
            if flavor and name not in self.bound and name not in self.module_names:
                return self.copy_loc(args[0], flavor) if len(args) == 1 else self.fresh(flavor)
        elif func.get("node_type") == "Attribute" and func.get("attr") == "copy" and not args:
            flavor = self.flavor_of(func.get("value"))
            if flavor in ("list", "dict", "set"):
                return self.copy_loc(func.get("value"), flavor)
        return None

    # ---- bindings

    def bind(self, name, loc):
        """`name` now denotes `loc`, or nothing tracked when `loc` is None."""
        if not isinstance(name, str):
            return
        self.versions[name] = self.versions.get(name, 0) + 1
        if loc is not None and not loc[1] and name not in self.closed:
            # only a closed list (`_alias_closed_lists`) keeps the fact that its slots are distinct
            self.distinct.discard(loc[0])
        if loc is not None and (name in self.captured or name in self.declared):
            self.distinct.discard(loc[0])  # code outside the walk can reach the container through the name
        if name in self.declared:
            return
        self.state.stale.pop(name, None)
        self.state.wb.pop(name, None)
        if loc is None:
            self.state.env.pop(name, None)
        else:
            self.state.env[name] = loc

    def widen(self, name, loc):
        """Where an assignment puts `name` when it binds it to `loc`. Inside a loop, a name moved deeper into
        the object it points into (`row = row[0]`) can move deeper on every pass. Such a move is followed on
        the first `_ALIAS_DEEPER_PASSES` passes; on a later pass the name is forgotten instead, so the walk
        settles, and a write made through the name after that is not seen."""
        old = self.state.env.get(name)
        if not (self.passes and loc is not None and old is not None and old[0] == loc[0]):
            return loc
        if len(loc[1]) <= len(old[1]) or self.passes[-1] <= _ALIAS_DEEPER_PASSES:
            return loc
        return None

    def lose_distinct(self, root):
        """A store, `del` or in-place change through the name `root` can put one object into two slots of the
        container the name reaches, so that container's slots are no longer known to be distinct."""
        loc = self.state.env.get(root) if isinstance(root, str) else None
        if loc is not None:
            self.distinct.discard(loc[0])

    def lose_distinct_escaping(self, stmt):
        """The containers whose slots stop being known distinct because the statement's own expressions hand
        the container itself to other code, bind another name to it, put it inside another value, return it
        or yield it (`_alias_escapes`)."""
        if not self.distinct:
            return
        node_type = stmt.get("node_type")
        quiet_keys = {"For": "iter", "If": "test", "While": "test", "Assert": "test", "Expr": "value"}
        exprs = [
            (key, value)
            for key, value in stmt.items()
            if key not in _ALIAS_BLOCK_KEYS and not key.startswith("_") and isinstance(value, (dict, list))
        ]
        len_ok = "len" not in self.bound and "len" not in self.module_names and "len" not in self.declared
        for name, loc in list(self.state.env.items()):
            if loc[1] or loc[0] not in self.distinct:
                continue
            for key, value in exprs:
                if quiet_keys.get(node_type) == key and _alias_is_name(value, name):
                    continue
                if _alias_escapes(value, name, len_ok):
                    self.distinct.discard(loc[0])
                    break

    def lose_distinct_by_call(self, chain, others):
        """A call changes the object `chain` names in place. When that object is the container itself, or
        another argument could be an object that exists elsewhere, the call may store one object in two
        slots."""
        held = self.state.env.get(chain[0])
        if (held is not None and not held[1] and not chain[1]) or not self.inert_args(others):
            self.lose_distinct(chain[0])

    def inert_args(self, args):
        """Whether every argument is a value that cannot be, or hold, an object that exists elsewhere: a
        constant, a display of constants, or a name known to hold a scalar."""
        for arg in args:
            if _alias_inert(arg):
                continue
            held = self.state.env.get(arg.get("id")) if isinstance(arg, dict) and arg.get("node_type") == "Name" else None
            if held is not None and not held[1] and self.flavor.get(held[0]) == "scalar":
                continue
            return False
        return True

    def unbind_targets(self, target):
        names = set()
        _alias_target_names(target, names)
        for name in names:
            self.bind(name, None)

    def bind_params(self, fn):
        args = fn.get("args") or {}
        for key in ("posonlyargs", "args", "kwonlyargs"):
            for arg in args.get(key) or []:
                self.bind_param(arg, True)
        for key in ("vararg", "kwarg"):
            self.bind_param(args.get(key), False)

    def bind_param(self, arg, escapes):
        """A parameter is a container the caller also sees, unless it collects the extra arguments."""
        if not isinstance(arg, dict) or not isinstance(arg.get("arg"), str):
            return
        name = arg["arg"]
        flavor = _alias_annotation_flavor(arg.get("annotation"), self.class_names) if escapes else None
        if flavor is None and name == "self":
            flavor = "obj"
        base = self.new_base(flavor, name if escapes else None)
        if escapes:
            self.params.add(base)
        self.state.env[name] = (base, ())

    # ---- writes and reads

    def loop_var(self, name):
        """`(iterated name, its location, the element's location, whether the loop writes changes back)`
        while `name` is the variable of a `for` loop over a name and still holds that element, else None."""
        wb = self.state.wb.get(name)
        env = self.state.env
        if wb is not None and env.get(name) == wb[2] and env.get(wb[0]) == wb[1]:
            return wb
        return None

    def base_name(self, base, fallback):
        names = sorted(n for n, loc in self.state.env.items() if loc == (base, ()))
        return names[0] if names else fallback

    def derives(self, base, source):
        """Whether `base` is a shallow copy of `source`, or of a copy of it."""
        seen = set()
        while base in self.copy_of and base not in seen:
            seen.add(base)
            base = self.copy_of[base]
            if base == source:
                return True
        return False

    def write(self, root, keys, what, line):
        """An in-place write to the object reached from `root` by `keys`. Every other name that sees that
        object, or one inside it, now holds an out-of-date copy."""
        if self.heap:
            return
        loc = self.lookup(root)
        if loc is None:
            return
        base, path = loc
        target = path + tuple(keys)
        if target and base in self.part_of:
            # an element of a copy taken from inside another container is that container's element too
            raise _AliasError(self.message({
                "kind": "copy", "line": line, "what": what, "left": self.base_name(base, root),
                "right": self.part_of[base], "left_copies_right": True, "right_copies_left": False,
            }, None))
        wb = self.loop_var(root)
        # why the other names go out of date: who wrote (a loop's own variable or another name) and where
        src = (frozenset({("loop", root) if wb is not None else ("name", root)}), base, frozenset({target}))
        for name in sorted(self.state.env):
            if name == root or (wb is not None and wb[3] and name == wb[0]):
                continue  # the loop writes the change back into the list it iterates
            other, other_path = self.state.env[name]
            if wb is not None and name == wb[0]:
                kind = "loop"
            elif other == base:
                kind = "alias"
            elif target and self.cls[other] == self.cls[base]:
                kind = "copy"
            else:
                continue
            if not _alias_prefix(other_path, target):
                continue
            if kind == "loop":
                left, right = name, root
            elif kind == "copy":
                left, right = self.base_name(base, root), name
            elif len(other_path) <= len(path):
                left, right = root, name + _alias_path_text(path[len(other_path):])
            else:
                left, right = root + _alias_path_text(other_path[len(path):]), name
            info = {
                "kind": kind, "line": line, "what": what, "left": left, "right": right,
                "left_copies_right": self.derives(base, other),
                "right_copies_left": self.derives(other, base),
                "src": src,
            }
            if name in self.captured or self.esc.get(other) == name:
                raise _AliasError(self.message(info, None))
            old = self.state.stale.get(name)
            if old is None:
                self.state.stale[name] = info
            elif _alias_src_join(old["src"], src) != old["src"]:
                self.state.stale[name] = dict(old, src=_alias_src_join(old["src"], src))

    @staticmethod
    def message(info, read_line):
        head = _alias_head(info["line"])
        seen = f" (read at line {read_line})" if read_line else ""
        left, right, what = info["left"], info["right"], info["what"]
        if info["kind"] == "loop":
            return (
                f"{head}the loop over '{left}' changes its element '{right}' in place ('{what}'), and in "
                f"Python the change is seen through '{left}'. The default translation writes a changed "
                f"element back only when the loop body changes '{right}' through a store into it, '+=' or a "
                f"container method such as append called on it, and never rebinds '{right}', leaves the "
                f"loop early or grows '{left}', so this change cannot be written back to '{left}'{seen}. "
                f"Change the element by index ({left}[i] = ...), or translate with --heap."
            )
        if info["kind"] == "copy":
            if info["left_copies_right"]:
                relation = f"'{left}' is a shallow copy of '{right}'"
            elif info["right_copies_left"]:
                relation = f"'{right}' is a shallow copy of '{left}'"
            else:
                relation = f"'{left}' and '{right}' are shallow copies of the same container"
            return (
                f"{head}{relation}: in Python they share their elements, and '{what}' mutates a shared "
                "element. The default translation copies the elements too, so the write would not be seen "
                f"through the other container{seen}. Translate with --heap, or write the changed element "
                "back into both containers."
            )
        return (
            f"{head}'{left}' and '{right}' would name the same object in Python, and '{what}' mutates it "
            "in place. The default translation copies on assignment, so the write would not be seen "
            f"through the other name{seen}. Translate with --heap for reference semantics, or write "
            "through a single name."
        )

    def check_reads(self, stmt, line):
        stale = self.state.stale
        if not stale:
            return
        for name in sorted(_alias_header_reads(stmt)):
            if name in stale and not self.reads_apart(stmt, name):
                raise _AliasError(self.message(stale[name], line))

    def reads_apart(self, stmt, name):
        """Whether the statement uses the out-of-date `name` only to read slots that no write reached: every
        use is `name[k1]...[kn]` without a slice, and the first slot `k1` differs from the first slot of each
        region the writes fell in. The name's copy is then right wherever the statement looks.

        That holds only while the name holds the whole container (`name` itself, not an element of one) and
        the container's slots are known to hold distinct new objects (`self.distinct`): two slots that hold
        one object are one region. A statement that stores into the name, or through it, is never a read: the
        stored value may be an object another slot holds.

        Only a closed list (`_alias_closed_lists`) keeps its base in `self.distinct`, and a closed list has
        no use outside its one counted loop. So the store guard, the slice, walrus, lambda and comprehension
        refusals of `_alias_slot_uses`, and the non-negative-offset test below are defense in depth that
        closedness makes unreachable today. They stay so that a later change to the closed-list scan does not
        silently lean on them being absent."""
        _, base, regions = self.state.stale[name]["src"]
        held = self.state.env.get(name)
        if (
            base is None or not regions or held is None or held[0] != base or held[1]
            or base not in self.distinct
        ):
            return False
        if name in _alias_store_roots(stmt):
            return False
        chains = []
        for key, value in stmt.items():
            if key in _ALIAS_BLOCK_KEYS or key.startswith("_") or not isinstance(value, (dict, list)):
                continue
            if not _alias_slot_uses(value, name, chains):
                return False
        # the variable and the version its loop's head bound last: a body rebinding makes another version
        counted = {(head[0], head[1][-1]) for head in self.heads.values() if head[1]}
        for indexes in chains:
            read = tuple(_alias_key(k, self.versions) for k in indexes)
            if any(
                not region or not _alias_keys_differ(read[0], region[0], self.heads) for region in regions
            ):
                return False
            # an index that is a variable is told apart from another by its offset only when the variable
            # is the one a `range` loop being walked counts up from zero: any other variable may be negative
            if any(key[0] == "v" and (key[1][0], key[1][2]) not in counted for key in read):
                return False
        return bool(chains)

    def same_object(self, a, b):
        """Whether two arguments name one object as far as the walk can tell: one name twice, or two
        expressions that track to one location."""
        if isinstance(a, dict) and a.get("node_type") == "Name" and _alias_is_name(b, a.get("id")):
            return True
        left = self.chain_loc(a)
        return left is not None and left == self.chain_loc(b)

    def check_distinct_params(self, callee, args, positions, line):
        """A parameter the callee mutates and another parameter given the same object are one object in
        Python, while the translation gives each parameter its own copy and hands the mutated ones back
        separately."""
        for pos in positions:
            for other, arg in enumerate(args):
                if other == pos or not self.same_object(args[pos], arg):
                    continue
                left, right = _alias_text(args[pos]), _alias_text(arg)
                if other in positions:
                    shown = f"'{left}' is" if left == right else f"'{left}' and '{right}' are"
                    raise _AliasError(
                        f"{_alias_head(line)}'{callee}' mutates more than one of its parameters, and "
                        f"{shown} passed for two of them: in Python both would name the same object, and "
                        "the default translation hands each mutated parameter back separately. Pass "
                        "distinct objects, or translate with --heap."
                    )
                raise _AliasError(
                    f"{_alias_head(line)}'{callee}' mutates the object passed as '{left}', and that object "
                    f"is also passed for another of its parameters as '{right}': in Python that parameter "
                    "sees the change, and the default translation gives each parameter its own copy. Pass "
                    "distinct objects, or translate with --heap."
                )

    def call_event(self, node, line):
        func = node.get("func")
        if not isinstance(func, dict):
            return
        line = node.get("_line") or line
        args = node.get("args") or []
        if func.get("node_type") == "Attribute":
            attr = func.get("attr")
            if node.get("_receiver_class") is not None:
                mutates = bool(node.get("_is_mutator") or node.get("_is_value_mutator"))
            else:
                mutates = attr in _MUTATING_METHODS
            chain = _alias_chain(func.get("value"), self.versions) if mutates else None
            if chain:
                self.lose_distinct_by_call(chain, args)
                self.write(chain[0], chain[1], f"{_alias_text(func.get('value'))}.{attr}(...)", line)
        elif func.get("node_type") == "Name":
            callee = func.get("id")
            # A position whose parameter the callee only copies before changing it leaves the caller's object
            # as it was (`_threaded_shared_positions`, stamped by `annotate_threaded_params`).
            shared = node.get("_threaded_shared_positions")
            names = node.get("_threaded_params") or []
            positions = []
            for k, p in enumerate(node.get("_threaded_positions") or []):
                if not isinstance(p, int) or p >= len(args):
                    continue
                if not isinstance(shared, list) or p in shared:
                    positions.append(p)
                elif not self.heap and _node_type(args[p]) in ("Subscript", "Attribute"):
                    # Not so for a subscript or attribute argument: closure conversion stores the callee's changed
                    # copy back into it (`threadedTargetsFor` in ClosureConvert.lean), a store Python never makes.
                    # Counting that as a write would not refuse it, since the loop generator writes the store back
                    # into the list too (`_threaded_call_effect`).
                    param = names[k] if k < len(names) else "?"
                    text = _alias_text(args[p])
                    raise _AliasError(
                        f"{_alias_head(line)}'{callee}' changes only a copy of its parameter '{param}', so in "
                        f"Python the call leaves '{text}' as it was, but the default translation stores the "
                        f"changed copy back into '{text}'. Make the copy under a new name instead of rebinding "
                        "the parameter."
                    )
            # A library mutator rebuilds its first argument (`heappush(xs, v)` after a `from` import).
            if is_library_mutator_call(func) and args and 0 not in positions:
                positions.append(0)
            if not self.heap:
                self.check_distinct_params(callee, args, positions, line)
            for pos in positions:
                chain = _alias_chain(args[pos], self.versions)
                if chain:
                    others = [a for i, a in enumerate(args) if i not in positions]
                    self.lose_distinct_by_call(chain, others)
                    self.write(chain[0], chain[1], f"{callee}(...)", line)

    def identity(self, a, b):
        """Whether the names `a` and `b` are certainly one object ("same") or certainly two ("distinct").
        Only whole containers are compared: a slot such as `grid[0]` can be replaced between two reads."""
        if a == b:
            return "same"
        env = self.state.env
        left, right = env.get(a), env.get(b)
        if left is None or right is None or left[1] or right[1]:
            return None
        if left == right:
            return "same"
        if {left[0], right[0]} <= self.born:
            return "distinct"
        if {left[0], right[0]} & self.born and {left[0], right[0]} & self.params:
            return "distinct"  # a container built here is never the object a parameter was given
        return None

    def compare_event(self, node, shadow):
        """Note the answer to an `is` / `is not` between two names; `finish_is` settles it."""
        if node.get("op") not in ("is", "isnot"):
            return
        left, right = node.get("left"), node.get("right")
        if any(_alias_is_singleton(n) or _alias_is_type_call(n) for n in (left, right)):
            return
        verdict = None
        if (
            isinstance(left, dict) and left.get("node_type") == "Name"
            and isinstance(right, dict) and right.get("node_type") == "Name"
            and left.get("id") not in shadow and right.get("id") not in shadow
        ):
            verdict = self.identity(left["id"], right["id"])
        self.is_seen.setdefault(id(node), (node, set()))[1].add(verdict)

    def reject_lambda_is(self, lam):
        """A lambda runs at some later point, when the names it compares may have moved, so an `is` in
        its body cannot be answered."""
        for node in _walk_json_nodes(lam):
            if not (isinstance(node, dict) and node.get("node_type") == "Compare"):
                continue
            operands = (node.get("left"), node.get("right"))
            if node.get("op") in ("is", "isnot") and not any(
                _alias_is_singleton(n) or _alias_is_type_call(n) for n in operands
            ):
                self.is_seen.setdefault(id(node), (node, set()))[1].add(None)

    def finish_is(self):
        """Stamp each `is` comparison that has one answer wherever it is reached, and reject the others."""
        for node, verdicts in self.is_seen.values():
            if len(verdicts) == 1 and None not in verdicts:
                node["_is_verdict"] = next(iter(verdicts))
            else:
                raise _AliasError(
                    f"{_alias_head(node.get('_line'))}'is' compares object identity, which the default "
                    "translation does not model, and these operands cannot be traced to one binding. "
                    "Compare values with ==, test against None, True or False, or bind both names from "
                    "one assignment in the same function."
                )

    def scan(self, node, line, comp=False, shadow=frozenset()):
        """Visit the expressions in `node` in evaluation order. A call inside a comprehension is not
        followed, so an in-place change it makes (`[out.append(x) for x in xs]`) goes unseen, and a lambda,
        which runs later, only has its `is` comparisons rejected."""
        if isinstance(node, list):
            for item in node:
                self.scan(item, line, comp, shadow)
            return
        if not isinstance(node, dict):
            return
        node_type = node.get("node_type")
        if node_type == "Lambda":
            self.reject_lambda_is(node)
            return
        if node_type in ("FunctionDef", "AsyncFunctionDef", "ClassDef"):
            return
        if node_type in _ALIAS_COMPS:
            inner = set(shadow)
            for gen in node.get("generators") or []:
                if isinstance(gen, dict):
                    _alias_target_names(gen.get("target"), inner)
            for value in node.values():
                self.scan(value, line, True, frozenset(inner))
            return
        for value in node.values():
            self.scan(value, line, comp, shadow)
        if node_type == "Call" and not comp:
            self.call_event(node, line)
        elif node_type == "Compare":
            self.compare_event(node, shadow)
        elif node_type == "NamedExpr" and not comp:
            self.unbind_targets(node.get("target"))

    # ---- statements

    def run(self, stmts):
        self.block(stmts)
        self.finish_is()

    def block(self, stmts):
        for stmt in stmts or []:
            if isinstance(stmt, dict) and not self.state.dead:
                for points in self.trying:
                    points.append(dict(self.state.stale))
                self.stmt(stmt)

    def stmt(self, s):
        node_type = s.get("node_type")
        line = s.get("_line")
        if node_type in ("FunctionDef", "AsyncFunctionDef", "ClassDef"):
            self.bind(s.get("name"), None)
            return
        if node_type in ("Import", "ImportFrom"):
            for alias in s.get("names") or []:
                self.bind(_imported_alias_name(alias) if isinstance(alias, dict) else None, None)
            return
        if node_type == "For":
            self.loop(s, line, self.for_head)
            return
        if node_type == "While":
            self.loop(s, line, self.while_head)
            return
        self.repair(s)
        self.lose_distinct_escaping(s)
        self.check_reads(s, line)
        self.scan(_alias_exprs(s), line)
        if node_type == "Assign":
            self.do_assign(s, line)
        elif node_type == "AugAssign":
            self.do_aug(s, line)
        elif node_type == "Delete":
            self.do_delete(s, line)
        elif node_type == "If":
            self.do_if(s)
        elif node_type == "Try":
            self.do_try(s)
        elif node_type == "With":
            for item in s.get("items") or []:
                if isinstance(item, dict):
                    self.unbind_targets(item.get("optional_vars"))
            self.block(s.get("body"))
        elif node_type == "Match":
            for name in _alias_scope_names([s])[0]:
                self.bind(name, None)
        elif node_type in ("Return", "Raise"):
            self.state.dead = True
        elif node_type in ("Break", "Continue") and self.jumps:
            breaks, continues = self.jumps[-1]
            (breaks if node_type == "Break" else continues).append(self.state.copy())
            self.state.dead = True

    def repair(self, s):
        """`n[k] = v`, where `v` holds the element that `n[k]` held and every write that left `n` out of date
        went into that element, puts the changed element back: `n` is up to date again. That runs before the
        statement's reads are checked, since it reads `n` too."""
        target, value = s.get("target"), s.get("value")
        if s.get("node_type") != "Assign" or s.get("targets"):
            return
        if not (isinstance(target, dict) and target.get("node_type") == "Subscript"):
            return
        owner = target.get("value")
        if not (
            isinstance(owner, dict) and owner.get("node_type") == "Name"
            and isinstance(value, dict) and value.get("node_type") == "Name"
        ):
            return
        env = self.state.env
        into, held = env.get(owner.get("id")), env.get(value.get("id"))
        info = self.state.stale.get(owner.get("id"))
        if into is None or held is None or info is None or into[0] != held[0]:
            return
        slot = into[1] + (_alias_key(target.get("slice"), self.versions),)
        _, base, where = info["src"]
        if (
            held[1] == slot and all(key[0] in ("c", "v", "a") for key in slot)
            and base == held[0] and all(path[:len(slot)] == slot for path in where)
        ):
            self.state.stale.pop(owner["id"], None)

    def do_assign(self, s, line):
        value = s.get("value")
        targets = s.get("targets") or [s.get("target")]
        pairs = _alias_unpack(targets[0], value) if len(targets) == 1 else None
        if pairs is not None:
            # `a, b = b, a` binds each name to the location of its own value
            locs = [self.eval_loc(v) for _, v in pairs]
            for (target, _), loc in zip(pairs, locs):
                self.assign_target(target, loc, line)
            return
        loc = self.eval_loc(value)
        for target in targets:
            self.assign_target(target, loc, line)

    def assign_target(self, target, loc, line):
        if not isinstance(target, dict):
            return
        node_type = target.get("node_type")
        if node_type == "Name":
            self.bind(target.get("id"), self.widen(target.get("id"), loc))
        elif node_type in ("Subscript", "Attribute"):
            chain = _alias_chain(target, self.versions)
            if chain is None:
                return
            root, keys = chain
            self.lose_distinct(root)  # the stored value may be an object that another slot holds
            self.write(root, keys[:-1], f"{_alias_text(target)} = ...", line)
        elif node_type in ("Tuple", "List") and not any(
            isinstance(e, dict) and e.get("node_type") == "Starred" for e in target.get("elts") or []
        ):
            # `a, b = pair` binds each target to one element of what `pair` holds; a dict gives its keys
            whole = loc is not None and not (not loc[1] and self.flavor.get(loc[0]) == "dict")
            for i, elt in enumerate(target.get("elts") or []):
                part = (loc[0], loc[1] + (("c", ("int", i), str(i)),)) if whole else None
                self.assign_target(elt, part, line)
        else:
            self.unbind_targets(target)

    def do_aug(self, s, line):
        target, value = s.get("target"), s.get("value")
        if not isinstance(target, dict):
            return
        # `+=` with a list on the right extends the container on the left in place
        adds_list = (
            s.get("op") == "add" and isinstance(value, dict)
            and (value.get("node_type") in ("List", "ListComp") or self.flavor_of(value) == "list")
        )
        if target.get("node_type") == "Name":
            name = target.get("id")
            held = self.state.env.get(name)
            flavor = self.flavor.get(held[0]) if held is not None and not held[1] else None
            if flavor in ("list", "set", "dict") or adds_list:
                # `xs += ys` extends `xs` in place
                if not self.inert_args([value]):
                    self.lose_distinct(name)
                self.write(name, (), f"{name} += ...", line)
            else:
                self.bind(name, None)
        else:
            chain = _alias_chain(target, self.versions)
            if chain is not None:
                # `row[k] += [x]` extends the element in place; `row[k] += 1` only replaces the slot
                self.lose_distinct(chain[0])
                keys = chain[1] if adds_list else chain[1][:-1]
                self.write(chain[0], keys, f"{_alias_text(target)} += ...", line)

    def do_delete(self, s, line):
        for target in s.get("targets") or []:
            if not isinstance(target, dict):
                continue
            if target.get("node_type") == "Name":
                self.bind(target.get("id"), None)
            else:
                chain = _alias_chain(target, self.versions)
                if chain is not None:
                    self.lose_distinct(chain[0])
                    self.write(chain[0], chain[1][:-1], f"del {_alias_text(target)}", line)

    def do_if(self, s):
        entry = self.state
        self.state = entry.copy()
        self.block(s.get("body"))
        taken = self.state
        self.state = entry.copy()
        self.block(s.get("orelse"))
        self.state = _alias_merge([taken, self.state])

    def do_try(self, s):
        entry = self.state.copy()
        points = []
        self.trying.append(points)
        self.block(s.get("body"))
        self.trying.pop()
        after_body = self.state
        # a handler can start before the body or after any statement in it, at any depth: it holds the
        # names that agree at the start and the end of the body, and a name out of date at any of those
        # points is out of date in it
        inside = _alias_merge([entry, after_body.copy(dead=False)])
        inside.stale = _alias_stale_union([inside.stale] + points)
        arms = []
        for handler in s.get("handlers") or []:
            if not isinstance(handler, dict):
                continue
            self.state = inside.copy()
            self.bind(handler.get("name"), None)
            self.block(handler.get("body"))
            arms.append(self.state)
        self.state = after_body.copy()
        self.block(s.get("orelse"))
        arms.append(self.state)
        self.state = _alias_merge(arms)
        if s.get("finalbody"):
            # `finally` also runs on the way out of arms that return or raise. It starts from the states the
            # arms end in, so a name that was out of date only partway through the body is not checked in it
            falls_through = not self.state.dead
            self.state = _alias_merge([arm.copy(dead=False) for arm in arms])
            self.block(s.get("finalbody"))
            if not falls_through:
                self.state.dead = True

    def signature(self, state):
        """What the rest of a loop's walk depends on in `state`: where each name points, which names are out
        of date and why, the loop variables, and the facts about each container these reach. Containers are
        numbered in order of first use, and a name's versions as current or older, so that two passes that
        build the same shapes from new objects compare equal."""
        bases, classes, older = {}, {}, {}

        def number(base):
            return None if base is None else bases.setdefault(base, len(bases))

        def keys(path):
            out = []
            for key in path:
                if key[0] != "v":
                    out.append(key[:2])
                    continue
                name, offset, version = key[1]
                if version == self.versions.get(name, 0):
                    out.append(("v", name, offset, "now"))
                else:
                    seen = older.setdefault(name, {})
                    out.append(("v", name, offset, seen.setdefault(version, len(seen))))
            return tuple(out)

        def place(loc):
            return number(loc[0]), keys(loc[1])

        env = tuple((n, place(state.env[n])) for n in sorted(state.env))
        free = tuple((n, number(self.free[n])) for n in sorted(self.free))
        wb = tuple((n, w[0], place(w[1]), place(w[2]), w[3]) for n, w in sorted(state.wb.items()))
        stale = tuple(
            (
                n, tuple(sorted(info["src"][0])), number(info["src"][1]),
                tuple(sorted((keys(p) for p in sorted(info["src"][2], key=repr)), key=repr)),
            )
            for n, info in sorted(state.stale.items())
        )
        facts = tuple(
            (
                self.flavor.get(b), self.esc.get(b), b in self.born, b in self.part_of,
                classes.setdefault(self.cls[b], len(classes)), b in self.distinct,
            )
            for b in list(bases)
        )
        return env, free, wb, stale, facts

    def loop(self, s, line, head):
        """Walk a loop body pass after pass, each pass from the state the one before ends in, until a pass
        would start from a state already walked. Every state the walk can reach has then been seen, so an
        `is` whose answer changes on a later iteration, or a write that reaches another name only on a
        later iteration, is found, unless it goes through a name that `widen` has forgotten. A loop still
        reaching new states after `_ALIAS_LOOP_PASSES` passes is an error. In a loop nested more than three
        deep the names the body binds are forgotten and the body is walked once, to keep the walk short."""
        entry = self.state.copy()
        breaks = []
        self.depth += 1
        if self.depth > 3:
            for name in _alias_scope_names(s.get("body") or [])[0]:
                self.state.env.pop(name, None)
                self.state.wb.pop(name, None)
        after, walked = [entry], set()
        self.passes.append(0)
        while True:
            point = self.signature(self.state)
            if point in walked:
                break
            if len(walked) == _ALIAS_LOOP_PASSES:
                hint = "Rebind" if self.heap else "Translate with --heap, or rebind"
                raise _AliasError(
                    f"{_alias_head(line)}the aliasing check follows a loop for at most {_ALIAS_LOOP_PASSES} "
                    "passes, and the names this loop binds still point somewhere new after that, so it "
                    f"cannot tell which of them name one object. {hint} fewer of the loop's names to one "
                    "another."
                )
            walked.add(point)
            self.passes[-1] = len(walked)
            continues = []
            self.jumps.append((breaks, continues))
            head(s, line, len(walked) == 1)
            self.block(s.get("body"))
            self.jumps.pop()
            # the loop is left from its head: before the first pass and after each pass
            after.append(_alias_merge([self.state] + continues))
            if after[-1].dead or self.depth > 3:
                break
            self.state = after[-1].copy()
        self.passes.pop()
        self.depth -= 1
        self.state = _alias_merge(after)
        self.leave_range(s, breaks)
        self.block(s.get("orelse"))
        self.state = _alias_merge([self.state] + breaks)

    def gives_keys(self, s, loc):
        """Whether the `for` statement `s`, over the object at `loc`, iterates a dict: one known to be, or one
        whose body indexes the iterated object with the loop variable, as `for k in d: d[k].append(1)`
        does."""
        flavor = None if loc[1] else self.flavor.get(loc[0])
        if flavor is not None:
            return flavor == "dict"
        target, text = s.get("target"), _alias_text(s.get("iter"))
        if not (isinstance(target, dict) and target.get("node_type") == "Name") or text == "...":
            return False
        return any(
            isinstance(n, dict) and n.get("node_type") == "Subscript"
            and _alias_text(n.get("value")) == text
            and _alias_is_name(n.get("slice"), target.get("id"))
            for n in _walk_json_nodes(s.get("body"))
        )

    def for_head(self, s, line, first):
        """Bind the variable of a `for` loop to an element of what it iterates. The iterable is evaluated
        once, before the first pass. On later passes a loop over a name goes on reading the list that name
        holds, so that list must still be up to date, unless only the loop's own variable wrote into it,
        which changes elements the loop is done with. A loop over a part of a container (`grid[0]`,
        `self.items`) is not checked there: that the container's name is out of date does not say whether
        the write reached the part the loop reads."""
        target, iterable = s.get("target"), s.get("iter")
        name = target.get("id") if isinstance(target, dict) and target.get("node_type") == "Name" else None
        if first:
            self.lose_distinct_escaping(s)
            self.check_reads(s, line)
            self.scan(_alias_exprs(s), line)
            loc = self.eval_loc(iterable)
            if loc is not None and self.gives_keys(s, loc):
                loc = None  # iterating a dict gives its keys, which are not values stored in it
            writes_back = id(s) not in self.top_fors and _alias_writes_back(s)
            self.iterated[id(s)] = (loc, writes_back)
        elif isinstance(iterable, dict) and iterable.get("node_type") == "Name":
            info = self.state.stale.get(iterable.get("id"))
            if info is not None and not info["src"][0] <= {("loop", name)}:
                raise _AliasError(self.message(info, line))
        loc, writes_back = self.iterated[id(s)]
        counted = self.counted_var(s)
        if counted is not None:
            self.retire_passes(s, counted, first)
        if loc is not None and name is not None:
            elem = (loc[0], loc[1] + (_ALIAS_ELEM_KEY,))
            self.bind(name, elem)
            over_name = isinstance(iterable, dict) and iterable.get("node_type") == "Name"
            if over_name and name not in self.declared:
                # a loop over a name; it writes its variable's in-place changes back when `writes_back`
                self.state.wb[name] = (iterable.get("id"), loc, elem, writes_back)
        else:
            self.unbind_targets(target)
        if counted is not None:
            self.heads[id(s)][1].append(self.versions[counted])

    def counted_var(self, s):
        """The variable of the `for` statement `s` when it is `for i in range(...)` over the builtin and no two
        passes get one number, none below zero: `range(stop)`, or a start that is a non-negative integer literal
        with no step or a positive literal one. The front end writes the builtin as a node of type `Range`
        (a call of a name the program binds stays a `Call`, which is never counted), and the loop generator
        reads the same node. None for any other loop, for a `Range` with a starred argument or a keyword, and
        when something can rebind the variable: a capture, a `global` or `nonlocal` declaration, or anything in
        the loop body (nested functions included) that binds or deletes it (`_alias_rebinds`), a walrus
        assignment included."""
        target, node = s.get("target"), s.get("iter")
        if not (
            isinstance(target, dict) and target.get("node_type") == "Name" and isinstance(target.get("id"), str)
            and isinstance(node, dict) and node.get("node_type") == "Range" and not node.get("keywords")
        ):
            return None
        name, args = target["id"], node.get("args") or []
        if (
            "range" in self.bound or "range" in self.module_names or "range" in self.declared
            or name in self.captured or name in self.declared or not 1 <= len(args) <= 3
            or any(_node_type(a) == "Starred" for a in args)
        ):
            return None
        if any(
            isinstance(n, dict) and n.get("node_type") == "NamedExpr"
            and isinstance(n.get("target"), dict) and n["target"].get("id") == name
            for n in _walk_json_nodes(s)
        ):
            return None
        if _alias_rebinds([s.get("body"), s.get("orelse")], name):
            return None  # every version of the variable the body sees must be the head's own
        if len(args) == 1:
            return name
        start = _alias_int(args[0])
        step = _alias_int(args[2]) if len(args) == 3 else 1
        return name if start is not None and start >= 0 and step is not None and step >= 1 else None

    def retire_passes(self, s, name, first):
        """At the head of a `range` loop over `name`: record that a new execution of the loop starts (`first`), or
        that the earlier passes are over. A region keyed by `name` at a version some earlier head bound is an
        earlier pass's slot; it becomes the key `("e", (name, offset, loop))`, which differs from the slot of
        the same offset at the version the head binds next (`_alias_keys_differ`)."""
        loop = id(s)
        if first:
            self.heads[loop] = (name, [])
            return
        seen = set(self.heads[loop][1])

        def retire(key):
            if key[0] == "v" and key[1][0] == name and key[1][2] in seen and key[1][1] >= 0:
                return ("e", (name, key[1][1], loop), key[2])
            return key

        _alias_rekey(self.state, retire)

    def leave_range(self, s, breaks):
        """On leaving a `range` loop, in the state it ends in and in each state a `break` left it in: the
        regions of its passes no longer tell its slots apart, since a later run of the loop starts at zero again,
        so each key of one becomes any element."""
        entry = self.heads.pop(id(s), None)
        if entry is None:
            return
        name, versions = entry
        seen = set(versions)

        def forget(key):
            if (key[0] == "e" and key[1][2] == id(s)) or (
                key[0] == "v" and key[1][0] == name and key[1][2] in seen
            ):
                return _ALIAS_ELEM_KEY
            return key

        for state in [self.state] + breaks:
            _alias_rekey(state, forget)

    def while_head(self, s, line, first):
        self.lose_distinct_escaping(s)
        self.check_reads(s, line)
        self.scan(_alias_exprs(s), line)


def check_value_semantics_aliasing(module_json, heap=False):
    """The error for the first aliasing shape that the value-semantics translation would get wrong, or None.

    Every name holds its own copy there, so an in-place write through one name to an object that another
    name also holds (`b = a; b.append(1)`, `run = d["runs"][0]; run["x"] = 1`), or to an element that a
    shallow copy shares with its original (`work = xs[:]; work[0].append(1)`), is invisible through the
    other name. Reading the other name afterward is what fails. Two parameters of one call that are the
    same name fail the same way. Under `heap` the references are real and none of this applies.

    Object identity has no value to compare either way. Each `is` between two names is answered from where
    the names were bound (one assignment makes one object, two new containers make two) and stamped as
    `_is_verdict`; an `is` that cannot be answered, and every call of the builtin `id`, is rejected."""
    if not (isinstance(module_json, dict) and module_json.get("node_type") == "Module"):
        return None
    body = module_json.get("body") or []
    class_names = _collect_module_class_names(module_json)
    module_names = set(class_names)
    for stmt in body:
        if not isinstance(stmt, dict):
            continue
        if stmt.get("node_type") in ("FunctionDef", "AsyncFunctionDef") and isinstance(stmt.get("name"), str):
            module_names.add(stmt["name"])
        elif stmt.get("node_type") in ("Import", "ImportFrom"):
            for alias in stmt.get("names") or []:
                name = _imported_alias_name(alias) if isinstance(alias, dict) else None
                if name:
                    module_names.add(name)
    library_fns = {
        id(fn)
        for cls in body
        if isinstance(cls, dict) and cls.get("_library")
        for fn in _iter_function_defs(cls)
    }
    # `len` is the builtin everywhere in the module: nothing binds the name, so `len(rows)` reads a length only
    len_free = "len" not in module_names and not _alias_rebinds(body, "len")
    try:
        id_call = _alias_id_call(body)
        if id_call is not None:
            raise _AliasError(
                f"{_alias_head(id_call.get('_line'))}id() exposes object identity, which the default "
                "translation does not model. Compare the values themselves, or key items by a value "
                "they already carry."
            )
        # under --heap the references are real, and only `is` needs the walk
        if not heap or _alias_has_is(body):
            bound, declared = _alias_scope_names(body)
            # the module's own `for` statements become folds, which never write an element back
            top_fors = {id(s) for s in body if isinstance(s, dict) and s.get("node_type") == "For"}
            captured = _alias_captured(body)
            _AliasScope(
                heap, class_names, module_names, captured, bound, declared, top_fors=top_fors,
                closed=_alias_closed_lists(body, captured | declared, len_free),
            ).run(body)
        for fn in _iter_function_defs(module_json):
            if fn.get("_foreign") or id(fn) in library_fns:
                continue
            fn_body = fn.get("body") or []
            if heap and not _alias_has_is(fn_body):
                continue
            bound, declared = _alias_scope_names(fn_body)
            captured = _alias_captured(fn_body)
            scope = _AliasScope(
                heap, class_names, module_names, captured,
                bound | _function_arg_names(fn), declared,
                closed=_alias_closed_lists(
                    fn_body, _function_arg_names(fn) | captured | declared, len_free and "len" not in bound,
                ),
            )
            scope.bind_params(fn)
            scope.run(fn_body)
    except _AliasError as err:
        return str(err)
    return None


def _lean_ident(name):
    """A safe Lean identifier from a Python name, or None if unusable."""
    return name if isinstance(name, str) and name.isidentifier() else None


def _backend_placeholder_command(stmt, idx, suffix=""):
    """Best-effort placeholder for a top-level statement the *Lean backend* could not translate
    (e.g. a `with` statement, which `node_visitor` emits IR for but the backend has no generator
    for, so it slips past the node-level fallback). Keeps the declaration's name where possible so
    references still resolve; the linter flags the `pyUnsupported` use.

    `suffix` is the run-twin suffix (`'rn`) for this pass, appended to the declared name so the twin
    calling this def still resolves it (e.g. `main'` -> `main''rn`)."""
    node_type = stmt.get("node_type", "statement") if isinstance(stmt, dict) else "statement"
    name = stmt.get("name") if isinstance(stmt, dict) else None
    msg = f"unsupported {node_type} (backend could not translate)"
    # The main entry-point body (`main'`) is awaited by the `main` wrapper, so it must stay a
    # runnable `IO Unit` — a `pyUnsupported` *value* there would dangle the wrapper's reference.
    if name in ("main", "main'"):
        return f'def {name}{suffix} : IO Unit := do\n  let _ := pyUnsupported "{msg}"\n  pure ()'
    ident = _lean_ident(name) or f"__py_unsup_backend_{idx}"
    return f'def {ident}{suffix} := pyUnsupported "{msg}"'


def _collect_user_names(body):
    """The user's module-scope function/class names — references to these get the `'rn` suffix in a
    run-twin (so `foo'rn` calls `bar'rn`, builds `CNN'rn`). NESTED functions (`def` inside `def`) are
    emitted as local `let` bindings regenerated in each twin, so their names must NOT be suffixed."""
    names = set()

    def walk(node):
        if isinstance(node, dict):
            nt = node.get("node_type")
            if nt in ("FunctionDef", "ClassDef"):
                n = node.get("name")
                if isinstance(n, str):
                    names.add(n)
                return  # a def/class boundary: its own body is a separate scope (nested = local)
            if nt in ("AsyncFunctionDef", "Lambda"):
                return
            for v in node.values():
                walk(v)
        elif isinstance(node, list):
            for it in node:
                walk(it)

    for stmt in body:
        walk(stmt)
    return sorted(names)


# Annotation heads (a `Subscript` value id) that denote a mutable container, for `--heap` universe
# collection. `tuple` is intentionally excluded — Python tuples are immutable value types.
_CONTAINER_ANN_HEADS = {
    "list", "List", "Sequence", "MutableSequence",
    "dict", "Dict", "Mapping", "MutableMapping",
    "set", "Set", "frozenset", "FrozenSet",
}


def _is_container_annotation(ann):
    """True when `ann` is a `list[...]`/`dict[...]`/`set[...]` annotation node."""
    if not isinstance(ann, dict) or ann.get("node_type") != "Subscript":
        return False
    val = ann.get("value")
    return isinstance(val, dict) and val.get("node_type") == "Name" and val.get("id") in _CONTAINER_ANN_HEADS


def _collect_container_annotations(node, acc=None, seen=None):
    """Every distinct mutable-container annotation node reachable in the (type-stamped) AST — from
    inferred `_ty` binder stamps, explicit `annotation`s, and inferred `_ret_ty`. Used by `--heap` to
    build a `Val` constructor per container type, including for local variables (not just fields)."""
    if acc is None:
        acc, seen = [], set()
    if isinstance(node, dict):
        for key in ("_ty", "annotation", "_ret_ty"):
            ann = node.get(key)
            if _is_container_annotation(ann):
                marker = json.dumps(ann, sort_keys=True)
                if marker not in seen:
                    seen.add(marker)
                    acc.append(ann)
        for value in node.values():
            _collect_container_annotations(value, acc, seen)
    elif isinstance(node, list):
        for item in node:
            _collect_container_annotations(item, acc, seen)
    return acc


# --- Class libraries ------------------------------------------------------------------------------
# A library implemented as Lean classes (`Libraries/datetime/DatetimeDef.lean`) declares them as JSON-IR
# `ClassDef`s (`Libraries.classLibraryDecls?`, served by the `libraryInfo` task). A program importing it
# gets those declarations injected, flagged `_library`, so class dispatch, effect analysis and type
# inference treat `date(...)`/`d.year`/`d + td` exactly like user classes; codegen skips those nodes
# and resolves the names through `open Libraries.<lib>`.

_CLASS_LIBRARY_CACHE: dict = {}


def _class_library(lib, client):
    """`(classdefs, exported names)` of a class library, or None."""
    if lib in _CLASS_LIBRARY_CACHE:
        return _CLASS_LIBRARY_CACHE[lib]
    try:
        text = (client.library_info().get("classLibraries") or {}).get(lib)
    except Exception:  # noqa: BLE001  (no backend: the import is left for the regular library path)
        text = None
    result = None
    if text:
        decls = json.loads(text)
        classes = decls.get("classes", [])
        for c in classes:
            c["_library"] = lib
        result = (classes, set(decls.get("exports", [])))
    _CLASS_LIBRARY_CACHE[lib] = result
    return result


def inject_class_libraries(module_json, client):
    """Resolve imports of class libraries: `import datetime` / `from datetime import date as d` become
    the library's classes by their own names (`datetime.date`, `d` → `date`), and the classes are
    injected. Returns the libraries injected (each needs `open Libraries.<lib>`)."""
    if not isinstance(module_json, dict) or module_json.get("node_type") != "Module":
        return []
    body = module_json.get("body", [])
    module_aliases, member_aliases, used = {}, {}, {}
    kept = []
    for stmt in body:
        nt = stmt.get("node_type") if isinstance(stmt, dict) else None
        if nt in ("Import", "ImportFrom"):
            names = stmt.get("names", [])
            mod = stmt.get("module") if nt == "ImportFrom" else None
            libs = [mod] if nt == "ImportFrom" else [a.get("name") for a in names]
            infos = {lib: _class_library(lib, client) for lib in libs if isinstance(lib, str)}
            if infos and all(infos.values()):
                for a in names:
                    alias = a.get("asname") or a.get("name")
                    if nt == "Import":
                        module_aliases[alias] = a.get("name")
                        used[a.get("name")] = infos[a.get("name")]
                    else:
                        member_aliases[alias] = a.get("name")
                        used[mod] = infos[mod]
                continue
        kept.append(stmt)
    if not used:
        return []
    exports = set().union(*(info[1] for info in used.values()))

    def rewrite(node):
        if isinstance(node, list):
            return [rewrite(x) for x in node]
        if not isinstance(node, dict):
            return node
        if (node.get("node_type") == "Attribute" and isinstance(node.get("value"), dict)
                and node["value"].get("node_type") == "Name" and node["value"].get("id") in module_aliases
                and node.get("attr") in exports):
            return {"node_type": "Name", "id": node["attr"], "ctx": node.get("ctx")}
        if node.get("node_type") == "Name" and node.get("id") in member_aliases:
            node = {**node, "id": member_aliases[node["id"]]}
        if node.get("library_module") in used:
            node = {k: v for k, v in node.items() if k not in ("library_module", "library_member")}
        return {k: rewrite(v) for k, v in node.items()}

    injected = [copy.deepcopy(c) for info in used.values() for c in info[0]]
    module_json["body"] = injected + rewrite(kept)
    return sorted(used)


def translate_to_lean(source_code, target="term", filepath = None, imports_add = True, best_effort=False, mode="both", prove_asserts=False, heap=False, client=None, generic_element=None, library_namespace=None):
    """Translate Python source to Lean via JSON IR and the Lean backend executable.

    `mode` selects the numeric semantics: "prove" (exact ℚ/ℝ, provable), "run" (Float, runnable), or
    "both" (default) — emit the provable version AND a runnable twin whose top-level defs/classes and
    the entry point are suffixed `'rn`, adjacently.

    `client` is the `LeanBackendClient` to translate through; defaults to the process-wide one. Pass
    an explicit client to reuse a single warm Lean process across many files."""
    global _NUMERIC_MODE, _RUN_SUFFIX, _USER_NAMES, _BEST_EFFORT, _HEAP_MODE, _GENERIC_ELEMENT
    global _LIBRARY_NAMESPACE
    _NUMERIC_MODE = "approx" if mode == "run" else "exact"
    _BEST_EFFORT = best_effort
    _GENERIC_ELEMENT = generic_element
    _LIBRARY_NAMESPACE = library_namespace
    _RUN_SUFFIX, _USER_NAMES = "", []
    client = client or _LEAN_BACKEND
    # Library facts (raising / IO members) drive the effect passes inside `translate_to_json`.
    refresh_library_info(client)
    try:
        json_ir = translate_to_json(source_code, filepath, best_effort=best_effort, raising_ops=not heap)
    except NotImplementedError as err:
        return {"result": False, "error": str(err)}
    ast_json = json.loads(json_ir)
    # Reference (`--heap`) semantics are opt-in only. `_module_needs_heap` is kept as a discovery tool
    # (a caller/harness can pass `heap=True` for the trie/linked-list problems it flags), but it never
    # flips the mode on its own: auto-enabling surprised value-semantics programs.
    _HEAP_MODE = heap
    class_libraries = inject_class_libraries(ast_json, client)
    _stamp_class_dispatch(ast_json)
    annotate_class_exception_effects(ast_json)

    # Whole-module type inference (best-effort): stamp `_ty` using interprocedural flow before the
    # per-statement translate loop, which cannot see across functions. Ferries JSON only — the
    # inference logic lives in Lean (`TypeInfer.inferModule`). On any failure the AST is unchanged.
    if ast_json.get("node_type") == "Module":
        ast_json = client.infer_types(ast_json)
        # Inference stamps operators that dispatch to a raising dunder; propagate those effects.
        annotate_class_exception_effects(ast_json)
        # Read by code generation, which refuses a use of a builtin's name that precedes the scope's
        # own assignment to it. Stamped here, after inference, beside the other annotations it reads.
        annotate_user_bound_names(ast_json)
        aliasing_error = check_value_semantics_aliasing(ast_json, heap=heap)
        if aliasing_error:
            return {"result": False, "error": aliasing_error}
        if heap:
            # Heap-effect propagation runs AFTER class dispatch (keys off `_class_ctor`/`_receiver_class`)
            # AND after inference, so a param inferred (`_ty`) — not just annotated — to be a container/
            # object is seen, matching the Lean side's ref-typing. Stamps `_heap_call` on calls to
            # heap-effectful user functions so they are awaited.
            annotate_heap_effects(ast_json)
            # Post-inference (so inferred `_ret_ty` is available): stamp calls whose callee returns a
            # mutable container, so the caller dereferences the returned object-ref.
            annotate_container_returning_calls(ast_json)

    if ast_json.get("node_type") == "Module":
        body = ast_json.get("body", [])
        # Under --heap, prepend a HeapPrelude node carrying the module's classes. It emits every
        # class `structure`, the per-program `Val` universe, and the `Storable`/`derive_storable%`
        # instances — all of which must precede the class members and functions that reference them.
        if heap and target == "command":
            classes = [s for s in body if isinstance(s, dict) and s.get("node_type") == "ClassDef"]
            # Collect every mutable-container type used anywhere (from inferred `_ty` stamps and
            # annotations), so local list/dict/set variables — not just class fields — get a `Val`
            # constructor. Inject the prelude when the program has classes OR uses any container OR
            # promotes a closure-captured scalar to a cell (`nonlocal n; n += k` allocates `Ref n`,
            # which needs the `Val` universe even when nothing else touches the heap).
            container_types = _collect_container_annotations(ast_json)
            promotes_cell = any(
                _body_promotes_variable_cell(fn) for fn in _iter_function_defs(ast_json)
            )
            if classes or container_types or promotes_cell:
                # In `both` mode the prelude renders the exact AND the runnable `'rn` twin of every
                # struct / `Val` constructor / `Storable` into one `Val` (the prelude is not itself
                # twinned by `node_passes`, so it must emit both halves in a single pass).
                body = [{"node_type": "HeapPrelude", "classes": classes,
                         "container_types": container_types,
                         "emit_twin": mode == "both"}] + body
                ast_json["body"] = body
        user_names = sorted(set(_collect_user_names(body)) | {
            f"{s['name']}!lib" for s in body if isinstance(s, dict) and s.get("_library")})
        code_key = f"lean_{target}"
        single = "approx" if mode == "run" else "exact"

        def node_passes(node):
            """Emission passes for one top-level node: (numericMode, runSuffix, userNames). In `both`
            mode only definitions/classes and the `__main__` guard get a runnable `'rn` twin (their
            names are suffixed); top-level constants/`del`/statements emit once (an unsuffixed twin
            would just redeclare the same global). `userNames` is passed on EVERY pass (not just the
            twin): it is what tells codegen a name is user-defined so a call to it can be
            `_root_`-qualified against Mathlib clashes; suffixing stays gated on the (empty-here)
            run suffix, so this does not suffix anything outside the twin."""
            nt = node.get("node_type")
            twinnable = nt in ("FunctionDef", "ClassDef", "Module") or (nt == "If" and node.get("is_main_guard"))
            if mode == "both" and twinnable:
                return [("exact", "", user_names), ("approx", "'rn", user_names)]
            return [(single, "", user_names)]

        last_backend_error = {"msg": None}

        def send_node(node):
            """Send `node` once per pass; return the list of code strings, or None on failure
            (stashing the backend's error in `last_backend_error`)."""
            global _NUMERIC_MODE, _RUN_SUFFIX, _USER_NAMES
            codes = []
            for nmode, suffix, unames in node_passes(node):
                _NUMERIC_MODE, _RUN_SUFFIX, _USER_NAMES = nmode, suffix, unames
                r = invoke_lean_backend(node, target, check=False, client=client)
                if r.get("result") is False or code_key not in r:
                    last_backend_error["msg"] = r.get("error")
                    return None
                codes.append(r[code_key])
            return codes

        def backend_placeholders(node):
            """A `pyUnsupported` placeholder for EACH emission pass (prove + run twin), so a
            degraded twinnable def still declares both `foo` and `foo'rn` — otherwise the run
            twin's references to `foo'rn` dangle."""
            parts = [
                _backend_placeholder_command(node, backend_unsup, suffix)
                for _nmode, suffix, _unames in node_passes(node)
            ]
            return "\n\n".join(parts)

        if target == "command":
            # Each part is (is_comment, text). Standalone comments attach to the next
            # part with a single newline so they read as leading comments, while real
            # declarations are separated by a blank line.
            code_parts = []
            mutual_groups = _mutual_recursion_groups(body)
            emitted_funcs = set()
            backend_unsup = 0
            func_by_name = {
                s.get("name"): s for s in body
                if isinstance(s, dict) and s.get("node_type") == "FunctionDef"
                and isinstance(s.get("name"), str)
            }

            def emit_function_group(name):
                """Emit `name`'s function — or its whole mutual group as one `Module` (→ a Lean
                `mutual … end`) — but first emit any callee functions it references that are not yet
                emitted. Python binds top-level `def`s lazily, so a function may call one defined
                later in the file; Lean needs the callee to precede the caller, so callees are pulled
                forward here (depth-first over the call DAG). Returns an error dict on a hard
                (non-best-effort) backend failure, else None."""
                nonlocal backend_unsup
                if name in emitted_funcs:
                    return None
                group = mutual_groups.get(name, frozenset([name]))
                callees = set()
                for m in group:
                    fn = func_by_name.get(m)
                    if fn is not None:
                        callees |= _body_calls_known_functions(fn.get("body", []), func_by_name.keys())
                for c in sorted(callees):
                    if c not in group and c not in emitted_funcs:
                        err = emit_function_group(c)
                        if err is not None:
                            return err
                if name in emitted_funcs:
                    return None
                stmt = func_by_name[name]
                if len(group) >= 2:
                    members = [
                        s for s in body
                        if isinstance(s, dict) and s.get("node_type") == "FunctionDef"
                        and s.get("name") in group
                    ]
                    module_node = {"node_type": "Module", "body": members}
                    codes = send_node(module_node)
                    if codes is None:
                        if best_effort:
                            logger.warning("best-effort: backend could not translate %s; replaced with pyUnsupported placeholder", name)
                            code_parts.append((False, backend_placeholders(stmt)))
                            backend_unsup += 1
                            emitted_funcs.update(group)
                            return None
                        detail = last_backend_error["msg"]
                        return {"result": False, "error": f"backend could not translate {name}" + (f": {detail}" if detail else "")}
                    for c in codes:
                        code_parts.append((False, c))
                    emitted_funcs.update(group)
                    return None
                codes = send_node(stmt)
                if codes is None:
                    if best_effort:
                        logger.warning("best-effort: backend could not translate a %s; replaced with pyUnsupported placeholder", stmt.get("node_type"))
                        code_parts.append((False, backend_placeholders(stmt)))
                        backend_unsup += 1
                        emitted_funcs.add(name)
                        return None
                    detail = last_backend_error["msg"]
                    return {"result": False, "error": f"backend could not translate {stmt.get('node_type')}" + (f": {detail}" if detail else "")}
                for c in codes:
                    code_parts.append((False, _inject_comments_into_lean(stmt, c)))
                emitted_funcs.add(name)
                return None

            for stmt in body:
                # A top-level Python `pass` is a true no-op, so there is no Lean command to emit.
                if stmt.get("node_type") in {"Pass", "Import", "ImportFrom"}:
                    continue
                if stmt.get("_library"):
                    continue  # an injected class-library declaration, compiled in `Libraries/`
                if stmt.get("node_type") in {"Comment", "DocString"}:
                    code_parts.append((True, _direct_comment_code(stmt)))
                    continue
                if stmt.get("node_type") == "FunctionDef" and stmt.get("name") in func_by_name:
                    if stmt.get("name") in emitted_funcs:
                        continue
                    err = emit_function_group(stmt.get("name"))
                    if err is not None:
                        return err
                    continue
                codes = send_node(stmt)
                if codes is None:
                    if best_effort:
                        logger.warning("best-effort: backend could not translate a %s; replaced with pyUnsupported placeholder", stmt.get("node_type"))
                        code_parts.append((False, backend_placeholders(stmt)))
                        backend_unsup += 1
                        continue
                    detail = last_backend_error["msg"]
                    return {"result": False, "error": f"backend could not translate {stmt.get('node_type')}" + (f": {detail}" if detail else "")}
                # Inline comment placeholders live inside each emitted version, so inject into the
                # prove version AND every `'rn` twin.
                for c in codes:
                    code_parts.append((False, _inject_comments_into_lean(stmt, c)))

            body_code = _join_command_parts(code_parts)
            if imports_add:
                # Every `import` must precede the first command in a Lean file. We list the
                # runtime imports, then the user's cross-file modules, then the `open`s.
                crossfile_imports = _crossfile_import_lines(body)
                # Heartbeats are the ONLY backstop against a non-terminating elaboration. A closed
                # program over reducible library fns can loop the elaborator (the "closed-program
                # kernel hang"); `maxHeartbeats 0` (unbounded) turns that into an infinite hang that
                # blocks the whole batch/overnight run. The limit is PER-DECLARATION, so a finite cap
                # never penalises large programs — it only fails a genuinely looping declaration.
                # NEVER 0: a bare def gets Lean's default (200000); proving gets 4× headroom for
                # `taste?`/`mvcgen` search.
                proving = "taste?" in body_code or "theorem " in body_code
                heartbeats = 800000 if proving else 200000
                # A library module is emitted into its own namespace and imports the runtime ONLY:
                # it lives inside `Libraries`, so importing `Libraries` (or the `PastaLean` root,
                # which imports it) would be a cycle.
                namespace = _LIBRARY_NAMESPACE or "PastaLean.User.Root"
                # `passta` carries the contract markers a converted library's own `Invariant`
                # lowers to, and depends on the runtime alone, so it is not part of the cycle.
                runtime_imports = (["import PastaLean.PyAPI",
                                    "import Libraries.passta.PasstaDef"] if _LIBRARY_NAMESPACE
                                   else ["import PastaLean", "import Libraries"])
                runtime_opens = (["open PastaLean"] if _LIBRARY_NAMESPACE else
                                 ["open PastaLean", "open Libraries",
                                  *[f"open Libraries.{lib}" for lib in class_libraries]])
                preamble_lines = [
                    *runtime_imports,
                    "import Std.Tactic.Do",
                    *crossfile_imports,
                    "",
                    *runtime_opens,
                    "open Std.Do",
                    "",
                    "set_option linter.all false", # shut up warnings which annoyingly popup in output
                    "",
                    f"set_option maxHeartbeats {heartbeats}",
                    "",
                    # User code lives in a dedicated namespace so a `def compare`/`def unique` resolves
                    # to the user's own definition (namespace precedence) instead of clashing with the
                    # Lean/Mathlib global of the same name — replacing the old `_root_`-qualification.
                    # `Root` is the placeholder for a single file; multi-file conversion uses
                    # `PastaLean.User.<Dir>.<File>`. PastaBench renames this placeholder to its
                    # per-problem namespace (no nesting).
                    f"namespace {namespace}",
                    "\n",
                ]
                if _GENERIC_ELEMENT:
                    # The bound element type the `.any` positions were emitted over. `PyOrd`
                    # supplies its Python `<`; the scoped instance that derives `<` from `Ord` is
                    # opened here only, so no other module's comparisons change.
                    g = _GENERIC_ELEMENT
                    # `PyLe` is BOUND, not derived from `Ord`: deriving it would give `PyAny` the
                    # `Ord`-collapsed `≤` (incomparable tags compare `.eq`), making `1 <= "a"` true
                    # inside the library while it is false everywhere else.
                    # `DecidableEq` is what `x.count(v)` needs; Lean includes a `variable` only
                    # where it is used, so a library without `count` is unaffected.
                    preamble_lines[-1:-1] = [
                        f"variable {{{g} : Type}} [Ord {g}] [Inhabited {g}] [DecidableEq {g}] "
                        f"[PastaLean.Generic.PyOrd {g}] [PastaLean.Generic.PyLe {g}]",
                        "",
                    ]
                    preamble_lines.insert(preamble_lines.index("open Std.Do") + 1,
                                          "open scoped PastaLean.Generic")
                full_code = "\n".join(preamble_lines) + body_code + f"\n\nend {namespace}\n"
            else:
                full_code = body_code
            # Lay an `mvcgen … invariants` spec's `with` closer on its own line (cosmetic), for both
            # the spliced and the `--leave-taste` forms.
            full_code = _newline_before_mvcgen_with(full_code)
            # Prove-and-replace pass: elaborate the assembled file in the warm backend so `taste?`
            # searches each assert, then splice the concrete winning tactic (or `sorry`) over each
            # `taste?`. Non-destructive — on any failure we leave the `taste?` obligations in place.
            counterexamples = []
            if prove_asserts and "taste?" in full_code:
                resp = client.prove_file(full_code)
                if resp and resp.get("result") and isinstance(resp.get("winners"), list):
                    full_code = _splice_taste_winners(full_code, resp["winners"])
                    counterexamples = [c for c in resp.get("counterexamples") or [] if c.get("kernel")]
                    full_code = _append_counterexample_theorems(full_code, counterexamples)
                    if resp.get("hasErrors"):
                        logger.warning("proveFile reported elaboration errors; some asserts may be left `sorry`.")
                else:
                    logger.warning("proveFile pass unavailable/failed; leaving `taste?` obligations in place.")
            return {"result": True, f"lean_{target}": full_code, "counterexamples": counterexamples}

        if len(body) == 1:
            result = invoke_lean_backend(body[0], target, client=client)
            if result.get("result") is False:
                return result
            code_key = f"lean_{target}"
            if code_key in result:
                result[code_key] = _inject_comments_into_lean(body[0], result[code_key])
            return result
        return {
            "result": False,
            "error": f"Target '{target}' only supports a single top-level statement; use --target command for full modules.",
        }

    if target == "command" and ast_json.get("node_type") in {"Comment", "DocString"}:
        return {"result": True, f"lean_{target}": _direct_comment_code(ast_json)}

    result = invoke_lean_backend(ast_json, target, client=client)
    if result.get("result") is False:
        return result
    code_key = f"lean_{target}"
    if code_key in result:
        result[code_key] = _inject_comments_into_lean(ast_json, result[code_key])
    return result
