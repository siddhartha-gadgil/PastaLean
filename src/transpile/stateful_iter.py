"""Stateful iterators, as a source rewrite.

PastaLean models an iterator as the whole immutable `List`, so a name bound to `iter(xs)` and
drained in two places restarts the second time: CPython's `nsmallest(2, [5,1,4,2,3])` is `[1, 2]`,
the eager model gives `[1, 1]`.

This pass gives such a name a CURSOR meaning instead — it holds the elements NOT yet produced — by
rewriting every consumer to advance it:

    it = iter(xs)                       it = list(xs)
    head = [e for i, e in               __pl_it_1 = list(zip(range(n), it))
             zip(range(n), it)]   ->    it = it[len(__pl_it_1):]
                                        head = [e for i, e in __pl_it_1]
    for e in it:                        for e in it:
        body                                it = it[1:]
                                            body

Nothing downstream changes: the rewritten shape is ordinary PastaLean input, and advancing `it`
inside the `for` that reads it is sound because the loop's collection is evaluated once on entry.
That also makes `break` faithful — the element already pulled stays consumed.

The pass is ALL-OR-NOTHING per name. A name is rewritten only when every one of its uses is a
consumer listed here; otherwise it is left exactly as written, `iter(` and all, so the translation
fails loudly rather than quietly answering from a restarted iterator.
"""

import ast

#: Builtins that read their one iterable argument to exhaustion. `any`/`all` short-circuit and
#: `enumerate`/`reversed` return a lazy view, so neither leaves the cursor in a state this pass knows.
_DRAINING = frozenset({"list", "tuple", "set", "frozenset", "sorted", "sum", "min", "max"})


def _iter_call_arg(node):
    """The `E` of `iter(E)`, or `None` if `node` is not that call."""
    if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "iter"
            and len(node.args) == 1 and not node.keywords
            and not isinstance(node.args[0], ast.Starred)):
        return node.args[0]
    return None


def _scopes(tree):
    """Every statement-body scope, outermost first: the module and each function, without the
    nested definitions inside them (a cursor captured by a closure is rejected anyway)."""
    yield tree
    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            yield node


def _own_nodes(scope):
    """`scope`'s own nodes, not descending into definitions nested in it."""
    todo = list(scope.body)
    while todo:
        n = todo.pop()
        yield n
        if not isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda, ast.ClassDef)):
            todo.extend(ast.iter_child_nodes(n))


class _Consumer:
    """One accepted use of a cursor: where it is, and how far it advances the cursor."""

    def __init__(self, kind, call=None, default=None):
        self.kind = kind          # "bind" | "resume" | "zip" | "next" | "drain"
        self.call = call
        self.default = default


def _classify(scope, name):
    """Map each occurrence of `name` in `scope` to the consumer that owns it, or return `None` if
    any occurrence is not a shape this pass can advance."""
    owners = {}                                        # id(Name node) -> _Consumer
    for node in _own_nodes(scope):
        # `it = iter(E)` — the binding itself.
        if isinstance(node, ast.Assign) and _iter_call_arg(node.value) is not None:
            for t in node.targets:
                if isinstance(t, ast.Name) and t.id == name:
                    owners[id(t)] = _Consumer("bind", node)
        # `for x in it:` — resumes where the last consumer left off.
        if isinstance(node, ast.For) and isinstance(node.iter, ast.Name) and node.iter.id == name:
            owners[id(node.iter)] = _Consumer("resume", node)
        # A generator's `for x in it` inside a comprehension drains it, like `list(it)` would.
        if isinstance(node, ast.comprehension) and isinstance(node.iter, ast.Name) \
                and node.iter.id == name:
            owners[id(node.iter)] = _Consumer("drain", node)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            fn = node.func.id
            pos = [a for a in node.args if not isinstance(a, ast.Starred)]
            # `zip(…, it)`: `it` advances by exactly the number of tuples produced, but only when it
            # is the LAST argument — an earlier one is pulled once more before a later one stops the
            # zip, and which argument stops it is not known here.
            if fn == "zip" and len(pos) == len(node.args) and pos \
                    and isinstance(pos[-1], ast.Name) and pos[-1].id == name:
                owners[id(pos[-1])] = _Consumer("zip", node)
            # `next(it, default)`: one element. The bare form raises `StopIteration` when empty,
            # which needs an exception this pass will not invent.
            elif fn == "next" and len(node.args) == 2 and not node.keywords \
                    and isinstance(node.args[0], ast.Name) and node.args[0].id == name:
                owners[id(node.args[0])] = _Consumer("next", node, node.args[1])
            # `sorted(it)`, `min(it, default=…)`: the cursor must be the only positional argument,
            # since `min(it, other)` is the two-argument form and reads nothing to exhaustion.
            elif fn in _DRAINING and len(node.args) == 1 \
                    and isinstance(node.args[0], ast.Name) and node.args[0].id == name:
                owners[id(node.args[0])] = _Consumer("drain", node)
    # Every occurrence must be owned. A `global`/`nonlocal` binding, a closure capture, or a plain
    # read (`f(it)`, `it[0]`) leaves one unowned and disqualifies the name.
    for node in ast.walk(scope):
        if isinstance(node, (ast.Global, ast.Nonlocal)) and name in node.names:
            return None
    for node in ast.walk(scope):
        if isinstance(node, ast.Name) and node.id == name and id(node) not in owners:
            return None
    # Every assignment to it must be an `iter(…)` binding, so the cursor meaning is the only one.
    for node in _own_nodes(scope):
        if isinstance(node, (ast.AugAssign, ast.AnnAssign)) and isinstance(node.target, ast.Name) \
                and node.target.id == name:
            return None
    if any(isinstance(a, ast.arg) and a.arg == name
           for a in ast.walk(scope) if isinstance(a, ast.arg)):
        return None
    return owners


def _slice_from(name, start):
    """`name[start:]`."""
    return ast.Subscript(ast.Name(name, ast.Load()),
                         ast.Slice(lower=start, upper=None, step=None), ast.Load())


def _assign(name, value):
    return ast.Assign(targets=[ast.Name(name, ast.Store())], value=value, type_comment=None)


class _Rewriter(ast.NodeTransformer):
    """Rewrites one scope's statement lists, hoisting each consumer's advance beside it."""

    def __init__(self, owners, counter):
        self.owners = owners          # id(Name node) -> _Consumer, for every accepted cursor
        self.counter = counter        # a one-element list, so the fresh names stay unique

    def _fresh(self):
        self.counter[0] += 1
        return f"__pl_it_{self.counter[0]}"

    def _hoist(self, stmt):
        """The statements that must run before `stmt`, after rewriting the consumers inside it."""
        before = []
        for arg in ast.walk(stmt):
            if not isinstance(arg, ast.Name) or id(arg) not in self.owners:
                continue
            consumer = self.owners[id(arg)]
            if consumer.kind in ("bind", "resume"):   # handled by `visit_Assign` / `visit_For`
                continue
            tmp = self._fresh()
            if consumer.kind == "zip":
                # The zip's own length is how far the cursor moved.
                before.append(_assign(tmp, ast.Call(ast.Name("list", ast.Load()),
                                                    [consumer.call], [])))
                before.append(_assign(arg.id, _slice_from(
                    arg.id, ast.Call(ast.Name("len", ast.Load()),
                                     [ast.Name(tmp, ast.Load())], []))))
                self._replace(stmt, consumer.call, tmp)
            elif consumer.kind == "next":
                # `next(it, d)` is `it[0]` when there is one, else `d`.
                before.append(_assign(tmp, ast.IfExp(
                    test=ast.Name(arg.id, ast.Load()),
                    body=ast.Subscript(ast.Name(arg.id, ast.Load()),
                                       ast.Constant(0), ast.Load()),
                    orelse=consumer.default)))
                before.append(_assign(arg.id, _slice_from(arg.id, ast.Constant(1))))
                self._replace(stmt, consumer.call, tmp)
            else:                                   # "drain" — the cursor itself is what is read
                before.append(_assign(tmp, ast.Call(ast.Name("list", ast.Load()),
                                                    [ast.Name(arg.id, ast.Load())], [])))
                before.append(_assign(arg.id, ast.List([], ast.Load())))
                self._replace(stmt, arg, tmp)
            break                                    # one consumer per statement; see `_accepts`
        return before

    @staticmethod
    def _replace(root, target, name):
        """Put `Name(name)` where `target` sits under `root`."""
        for parent in ast.walk(root):
            for field, value in ast.iter_fields(parent):
                if value is target:
                    setattr(parent, field, ast.Name(name, ast.Load()))
                elif isinstance(value, list):
                    for i, item in enumerate(value):
                        if item is target:
                            value[i] = ast.Name(name, ast.Load())

    def _body(self, stmts):
        out = []
        for stmt in stmts:
            stmt = self.visit(stmt)
            out.extend(self._hoist(stmt))
            out.append(stmt)
        return out

    def generic_visit(self, node):
        for field, value in ast.iter_fields(node):
            if isinstance(value, list) and value and all(isinstance(s, ast.stmt) for s in value):
                setattr(node, field, self._body(value))
            elif isinstance(value, list):
                setattr(node, field, [self.visit(v) if isinstance(v, ast.AST) else v
                                      for v in value])
            elif isinstance(value, ast.AST):
                setattr(node, field, self.visit(value))
        return node

    def visit_Assign(self, node):
        """`it = iter(E)` becomes `it = list(E)`: the elements not yet produced."""
        if (len(node.targets) == 1 and isinstance(node.targets[0], ast.Name)
                and id(node.targets[0]) in self.owners
                and self.owners[id(node.targets[0])].kind == "bind"):
            node.value = ast.Call(ast.Name("list", ast.Load()), [_iter_call_arg(node.value)], [])
            return node
        return self.generic_visit(node)

    def visit_For(self, node):
        """`for x in it:` pulls one element per turn, so the body starts by dropping it."""
        node.body = self._body(node.body)
        node.orelse = self._body(node.orelse)
        if isinstance(node.iter, ast.Name) and id(node.iter) in self.owners \
                and self.owners[id(node.iter)].kind == "resume":
            node.body.insert(0, _assign(node.iter.id, _slice_from(node.iter.id, ast.Constant(1))))
        return node


def _accepts(scope, owners):
    """Reject a cursor whose consumer sits where hoisting would change when it runs: a condition
    that may not be evaluated, or an inner comprehension generator that is evaluated once per
    element of the outer one."""
    for stmt in scope.body:
        for node in ast.walk(stmt):
            if isinstance(node, (ast.If, ast.While)):
                if any(id(n) in owners for n in ast.walk(node.test) if isinstance(n, ast.Name)):
                    return False
            if isinstance(node, (ast.BoolOp, ast.IfExp, ast.Lambda)):
                if any(id(n) in owners for n in ast.walk(node) if isinstance(n, ast.Name)):
                    return False
            if isinstance(node, (ast.ListComp, ast.SetComp, ast.GeneratorExp, ast.DictComp)):
                for gen in node.generators[1:]:
                    if any(id(n) in owners for n in ast.walk(gen) if isinstance(n, ast.Name)):
                        return False
    # One consumer per statement: `_hoist` advances a single cursor per statement, and two in one
    # statement would also need CPython's left-to-right order pinned down.
    for stmt in _own_nodes(scope):
        if not isinstance(stmt, ast.stmt):
            continue
        calls = {id(c.call) for n in ast.walk(stmt) if isinstance(n, ast.Name)
                 and id(n) in owners for c in [owners[id(n)]]
                 if c.kind in ("zip", "next", "drain")}
        if len(calls) > 1:
            return False
    return True


def rewrite_stateful_iterators(tree):
    """Give every name bound to `iter(…)` a cursor meaning, where this pass can see all of its uses.

    Returns the names it rewrote, for diagnostics. A name it cannot account for is left untouched,
    `iter(` included, so the translation fails rather than restarting the iterator."""
    counter = [0]
    rewritten = []
    for scope in _scopes(tree):
        candidates = []
        for node in _own_nodes(scope):
            if isinstance(node, ast.Assign) and _iter_call_arg(node.value) is not None:
                for t in node.targets:
                    if isinstance(t, ast.Name) and t.id not in candidates:
                        candidates.append(t.id)
        owners = {}
        accepted = []
        for name in candidates:
            own = _classify(scope, name)
            if own is None:
                continue
            owners.update(own)
            accepted.append(name)
        if not accepted or not _accepts(scope, owners):
            continue
        scope.body = _Rewriter(owners, counter)._body(scope.body)
        rewritten.extend(accepted)
    if rewritten:
        ast.fix_missing_locations(tree)
    return rewritten


def _alias_target(node):
    """The callable `F` of an alias binding `a = F`: a bare name or a `mod.member`, never a call."""
    if isinstance(node, ast.Name):
        return node
    if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
        return node
    return None


def resolve_call_only_aliases(tree):
    """`_heapreplace = _heapreplace_max`, then only `_heapreplace(…)`: substitute the callee.

    A local name that merely renames a function, and is never passed on or stored, carries no
    information the call sites do not. Resolving it here is what lets a function the transpiler
    lowers SPECIALLY at its call site — a library member, or a user function whose mutated
    parameters are threaded through its result — be reached through an alias at all. Left as a
    value it has no Lean term to be: `heapq._heapreplace_max` names a mutation, not a function.

    Returns the aliases it resolved. A name used as a value anywhere is left alone."""
    resolved = []
    for scope in _scopes(tree):
        binds = {}                                   # alias -> (assign stmt, callee node)
        assigned = {}                                # name -> how many times it is a Store target
        for node in _own_nodes(scope):
            for t in (node.targets if isinstance(node, ast.Assign) else
                      [node.target] if isinstance(node, (ast.AugAssign, ast.AnnAssign)) else []):
                for n in ast.walk(t):
                    if isinstance(n, ast.Name):
                        assigned[n.id] = assigned.get(n.id, 0) + 1
            if isinstance(node, ast.Assign) and len(node.targets) == 1 \
                    and isinstance(node.targets[0], ast.Name):
                callee = _alias_target(node.value)
                if callee is not None:
                    binds[node.targets[0].id] = (node, callee)
        for alias, (stmt, callee) in list(binds.items()):
            base = callee.id if isinstance(callee, ast.Name) else callee.value.id
            uses_ok = assigned.get(alias, 0) == 1 and assigned.get(base, 0) == 0
            if uses_ok:
                for n in ast.walk(scope):
                    if isinstance(n, ast.Global) and alias in n.names or \
                            isinstance(n, ast.Nonlocal) and alias in n.names:
                        uses_ok = False
            if uses_ok:
                # Every load of the alias must be the CALLEE of a call, never an argument.
                called = {id(c.func) for c in ast.walk(scope) if isinstance(c, ast.Call)}
                for n in ast.walk(scope):
                    if isinstance(n, ast.Name) and n.id == alias and isinstance(n.ctx, ast.Load) \
                            and id(n) not in called:
                        uses_ok = False
            if not uses_ok:
                del binds[alias]
        if not binds:
            continue
        for node in ast.walk(scope):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) \
                    and node.func.id in binds:
                node.func = copy_node(binds[node.func.id][1])
        drop = {id(stmt) for stmt, _ in binds.values()}
        _drop_statements(scope, drop)
        resolved.extend(binds)
    if resolved:
        ast.fix_missing_locations(tree)
    return resolved


def copy_node(node):
    """A detached copy, so one callee can be spliced into several call sites."""
    return ast.parse(ast.unparse(node), mode="eval").body


def _drop_statements(scope, drop):
    """Remove the statements whose `id` is in `drop`, wherever they sit under `scope`."""
    for parent in ast.walk(scope):
        for field, value in ast.iter_fields(parent):
            if isinstance(value, list) and any(isinstance(s, ast.stmt) for s in value):
                kept = [s for s in value if id(s) not in drop]
                if len(kept) != len(value):
                    setattr(parent, field, kept or [ast.Pass()])
