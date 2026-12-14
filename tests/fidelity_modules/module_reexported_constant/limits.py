# Imports the constant, uses it, and passes it on to whoever imports this module.
from base_limits import LIMIT


def scaled(n: int) -> int:
    return n * LIMIT
