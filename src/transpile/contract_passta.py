"""Older import path for the contract vocabulary; see `pastalean.contracts`."""

from ..contracts import *  # noqa: F401,F403
from ..contracts import CONTRACT_FUNCS, MARKER_MODULES

__all__ = [*CONTRACT_FUNCS, "CONTRACT_FUNCS", "MARKER_MODULES"]
