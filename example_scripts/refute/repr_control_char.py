# repr escapes a control character the way CPython does: BEL (U+0007) is the six characters '\x07', not a quote,
# the raw BEL and a quote. The first two contracts state the raw-character form, which is false in CPython, so all
# three worlds must refute them; the last two state CPython's form and must be proved.
from contracts import *


def bel() -> str:
    return "\x07"


def bel_len_raw_form() -> str:
    Ensures(len(repr(Result())) == 3)
    return bel()


def bel_text_raw_form() -> str:
    Ensures(repr(Result()) == "'" + "\x07" + "'")
    return bel()


def bel_len() -> str:
    Ensures(len(repr(Result())) == 6)
    return bel()


def bel_text() -> str:
    Ensures(repr(Result()) == "'\\x07'")
    return bel()
