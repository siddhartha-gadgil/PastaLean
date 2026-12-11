# Raises the limit it imported, which leaves the defining module's limit as it was.
from limits_base import LIMIT

if LIMIT > 50:
    LIMIT = LIMIT * 2


def tuned(n: int) -> int:
    return n + LIMIT
