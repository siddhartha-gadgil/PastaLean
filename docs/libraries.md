# Libraries translated from CPython sources

A Python-module library (`bisect`, `heapq`, …) can be produced by PastaLean itself from CPython's own
pure-Python source, instead of being written by hand. The source, the edits PastaLean needs, and the
generated Lean are kept apart, so each can be reviewed and the generated file is never edited.

```
Libraries/<lib>/source/<module>.py     the CPython file, copied as-is (`vendor`); never edited
Libraries/<lib>/source/patch.diff      optional: minimal edits for the translator (type annotations)
Libraries/<lib>/source/manifest.json   CPython version, SHA-256 of each file, build options
Libraries/<lib>/Generated/<Mod>.lean   `build` output, namespace `Libraries.<lib>`; never edited
Libraries/<lib>/Mapping.lean           hand-written dispatch glue: Python member → Lean name
```

```bash
pastalean libraries vendor bisect bisect   # copy CPython 3.14's bisect.py, record its hash
pastalean libraries build bisect           # patch, translate, write Generated/Bisect.lean, compile-check
pastalean libraries test bisect            # differential test against CPython (random calls)
```

`build` refuses a vendored file whose hash no longer matches the manifest: edits go in `patch.diff`.

## What a build does

1. Copy the vendored files, apply `patch.diff`.
2. Drop the module's `if __name__ == "__main__":` block and the functions listed in `exclude`
   (not translatable yet; they stay hand-written).
3. Specialise on each parameter listed in `specialize_none` (see below).
4. Translate in both twins, strict (no `pyUnsupported` placeholders), and rewrite the result as a
   library module: namespace `Libraries.<lib>`, no import of the `Libraries` umbrella, a banner with
   the source file and its hash.
5. Compile-check the generated file.

## Manifest options

```json
{ "cpython": "3.14.7",
  "files": { "bisect.py": "<sha256>" },
  "specialize_none": ["key"],
  "exclude": ["merge"] }
```

- **`specialize_none`**: a parameter whose `None` default selects a different behaviour, such as
  `key=None`. Each function taking it is split into `f` (parameter dropped, `param is None` folded to
  true, dead branches removed) and `f_<param>` (parameter required, folded to false). Calls passing the
  parameter go to `f_<param>`. Without the split, one Lean type cannot cover both: without a key,
  `bisect` compares elements to `x`; with one, it compares `key(element)` to `x`. If the parameter is
  annotated `Callable[[T], K]`, the `f` variant reads `K` as `T`.
- **`exclude`**: top-level functions left out of the translation.

## Generic functions

CPython's library code is untyped, and its functions are generic. A patch adds `TypeVar` annotations
(`a: list[T], x: T`), and PastaLean translates a function whose annotations mention `T` with a Lean
type parameter: `def bisect_right {T : Type} [PyVal T] [DecidableEq T] (a : List T) (x : T) …`.
`PyVal` (`PastaLean/PyAPI/Generic.lean`) bundles the protocols generated code uses on such values
(comparison, equality, hashing, printing, truthiness, a default); any type with those instances has
one. The runnable twin omits `[DecidableEq T]` (`Float` has none). Tuples compare lexicographically, as
in Python. At a call, a generic callee's result type is solved from the argument types.

## Differential test

`pastalean libraries test <lib>` generates random calls of every public function from its
annotations (lists, ints, `int | None`, a few fixed `key` lambdas), runs them through the translated
code (a generated `main` printing each result and each list argument afterwards, or that it raised)
and through CPython's own module, and compares line by line. A call where CPython raises `IndexError`
or `KeyError` and the Lean does not is reported as a known gap: the runnable twin records an
out-of-range access as a runtime error and carries on, instead of raising a catchable exception.

| Library | Source | Patch | Functions | Test |
|---|---|---|---|---|
| `bisect` | CPython 3.14.7 `bisect.py` | annotations | 8 (4 plus 4 keyed variants), 2 aliases | 64 calls agree; 9 `IndexError` gaps (`hi` past the end) |
| `heapq` | CPython 3.14.7 `heapq.py` | annotations | 14 (`merge`, `nsmallest`, `nlargest` excluded) | 80 calls agree; 5 `IndexError` gaps (popping an empty heap) |

## Translator features this relies on

These are general translator features, used by user programs too:

- `TypeVar` generics as Lean type parameters (`_erase_type_variables`, `Codegen.suffixIfUserName`,
  `FuncDef.addDeclBinders`); an alias of a generic function is `def g := @f`.
- **Mutated parameters** (`_thread_mutated_params`): a function mutating a list/dict/set parameter in
  place returns it too, and each call writes it back (value semantics, as for mutating methods;
  `docs/design-choices.md` §15).
- `if x is None: x = e` narrows `x` from `Optional[T]` to `T`; `y if x is None else x` types as `T`.
- Keyword-only parameters with defaults are passed by name.
