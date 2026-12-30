"""PastaLean's contract vocabulary for annotating Python.

    from pastalean.contracts import *

    def fact(n: int) -> int:
        Requires(n >= 0)
        Ensures(Result() >= 1)
        ...

Each marker asserts its condition and returns it, so an annotated program still runs under
CPython. The transpiler recognises the markers by name and lowers them to proof obligations in the
emitted Lean. `docs/resources/contract-prompt-system.md` describes what each one means and how to
write conditions PastaLean can prove.

Note that the older spellings `contracts` and `contract_passta` are still accepted by the
transpiler; `MARKER_MODULES` lists every module name it recognises.
"""

from typing import (
    Any,
    Optional,
    Type,
    TypeVar,
)

# Module names a source may import the markers from. `pastalean.contracts` is canonical; the other
# two are older spellings that stay recognised. `transpile/contract_qa/unit.py` repeats this list
# because that package also runs with `src/transpile` alone on the path.
MARKER_MODULES = ("pastalean.contracts", "contracts", "contract_passta")

T = TypeVar("T")
V = TypeVar("V")

CONTRACT_FUNCS = [
    "Requires",
    "Ensures",
    "Exsures",
    "Invariant",
    "Decreases",
    "Assume",
    "Assert",
    "Refute",
    "Result",
    "ResultT",
    "Old",
    "Implies",
    "Forall",
    "Unfold",
    "isNaN",
    "Reveal",
]


def _check_bool(expr: bool) -> bool:
    """Validate a contract condition at runtime and return it unchanged."""
    assert expr
    return expr

def Requires(expr: bool) -> bool:
    return _check_bool(expr)

def Ensures(expr: bool) -> bool:
    return _check_bool(expr)

def Exsures(exception: type, expr: bool) -> bool:
    return _check_bool(expr)

def Invariant(expr: bool) -> bool:
    return _check_bool(expr)


def Decreases(expr: Optional[int], condition: bool = True) -> bool:
    if condition:
        return _check_bool(expr is not None)
    return True


def Assume(expr: bool) -> None:
    _check_bool(expr)


def Assert(expr: bool) -> bool:
    return _check_bool(expr)


def Refute(expr: bool) -> bool:
    return _check_bool(not expr)

def Result() -> Any:
    return None

def ResultT(value: V) -> V:
    """
    Like Result() but explicitly typed to avoid Any types.
    """
    return value


def Old(value: T) -> T:
    """A parameter's value on ENTRY, for a postcondition about a mutated parameter.

    Spec-only: by the time an `Ensures` runs under CPython the entry value is gone, so this is the
    identity and an `Old`-bearing clause is not checked at runtime.
    """
    return value


def Implies(lhs: bool, rhs: bool) -> bool:
    return (not lhs) or rhs


def Forall(*_args: Any, **_kwargs: Any) -> bool:
    return True


def Unfold(expr: T) -> T:
    return expr


def isNaN(expr: float) -> bool:
    return expr != expr


def Reveal(expr: T) -> T:
    return expr


__all__ = list(CONTRACT_FUNCS)
