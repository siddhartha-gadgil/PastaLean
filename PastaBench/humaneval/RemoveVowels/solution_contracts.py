from pastalean.contracts import *


def remove_vowels(text):
    """
    remove_vowels is a function that takes string and returns string without vowels.
    >>> remove_vowels('')
    ''
    >>> remove_vowels("abcdef\nghijklm")
    'bcdf\nghjklm'
    >>> remove_vowels('abcdef')
    'bcdf'
    >>> remove_vowels('aaaaa')
    ''
    >>> remove_vowels('aaBAA')
    'B'
    >>> remove_vowels('zbcd')
    'zbcd'
    """
    Ensures(Result() == "".join([c for c in text if c not in "aeiouAEIOU"]))
    return "".join(list(filter(lambda ch: ch not in "aeiouAEIOU", text)))