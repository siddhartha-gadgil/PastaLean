from pastalean.contracts import *

def check_if_last_char_is_a_letter(txt):
    '''
    Create a function that returns True if the last character
    of a given string is an alphabetical character and is not
    a part of a word, and False otherwise.
    Note: "word" is a group of characters separated by space.

    Examples:
    check_if_last_char_is_a_letter("apple pie") ➞ False
    check_if_last_char_is_a_letter("apple pi e") ➞ True
    check_if_last_char_is_a_letter("apple pi e ") ➞ False
    check_if_last_char_is_a_letter("") ➞ False 
    '''
    Ensures(Result() == (len(txt) > 0 and txt[-1].isalpha() and (len(txt) == 1 or txt[-2] == " ")))

    if len(txt) == 0:
        Assert(len(txt) == 0)
        return False
    
    Assert(len(txt) > 0)

    if len(txt) == 1:
        Assert(len(txt) == 1)
        return txt.isalpha()
    
    Assert(len(txt) >= 2)
    return txt[-1].isalpha() and txt[-2] == " "