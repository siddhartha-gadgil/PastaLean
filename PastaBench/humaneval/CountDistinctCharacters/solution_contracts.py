from pastalean.contracts import *


def count_distinct_characters(string: str) -> int:
    """ Given a string, find out how many distinct characters (regardless of case) does it consist of
    >>> count_distinct_characters('xyzXYZ')
    3
    >>> count_distinct_characters('Jerry')
    4
    """
    Ensures(0 <= Result())
    Ensures(Result() <= len(string))
    return len(set(string.lower()))