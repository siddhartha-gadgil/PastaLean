from pastalean.contracts import *


def string_to_md5(text):
    """
    Given a string 'text', return its md5 hash equivalent string.
    If 'text' is an empty string, return None.

    >>> string_to_md5('Hello world') == '3e25960a79dbc69b674cd4ec67a72c62'
    """
    # md5 itself relies on hashlib (unsupported by PastaLean); the only
    # faithfully-representable behaviour is the empty-string case.
    Ensures(text != "" or Result() is None)

    if text == "": return None
    import hashlib
    m = hashlib.md5()
    m.update(text.encode("utf-8"))
    return m.hexdigest()
