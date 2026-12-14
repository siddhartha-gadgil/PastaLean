from contracts import *


# The postcondition allows two levels, "LOW" and "MEDIUM", but a score from 4 to 6 gives "MED",
# a substring of "MEDIUM" that is not one of the two: membership in a tuple of strings is equality
# with a member. The refuter finds a score from 4 to 6.
def risk_level(score: int) -> str:
    Ensures(Result() in ("LOW", "MEDIUM"))
    return "LOW" if score < 4 else ("MED" if score <= 6 else "MEDIUM")
