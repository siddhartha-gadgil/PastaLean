from typing import *
from pastalean.contracts import *

def is_sorted(lst: List[int]):
    '''
    Given a list of numbers, return whether or not they are sorted
    in ascending order. If list has more than 1 duplicate of the same
    number, return False. Assume no negative numbers and only integers.

    Examples
    is_sorted([5]) ➞ True
    is_sorted([1, 2, 3, 4, 5]) ➞ True
    is_sorted([1, 3, 2, 4, 5]) ➞ False
    is_sorted([1, 2, 3, 4, 5, 6]) ➞ True
    is_sorted([1, 2, 3, 4, 5, 6, 7]) ➞ True
    is_sorted([1, 3, 2, 4, 5, 6, 7]) ➞ False
    is_sorted([1, 2, 2, 3, 3, 4]) ➞ True
    is_sorted([1, 2, 2, 2, 3, 4]) ➞ False
    '''
    Requires(all(x >= 0 for x in lst))
    # THE POINT: an exact iff with the pairwise ordering AND the "at most two copies of any value"
    # side condition. Stated against adjacent pairs, not against `sorted(lst)`, so it is a claim
    # about the ordering itself rather than a restatement of a library call.
    Ensures(Result() == (
        all(lst.count(x) <= 2 for x in lst)
        and all(lst[i] <= lst[i + 1] for i in range(len(lst) - 1))
    ))
    # Answering True forces both halves separately: no value occurs three times ...
    Ensures(Result() == False or all(lst.count(x) <= 2 for x in lst))
    # ... and the list is non-decreasing at every adjacent position.
    Ensures(Result() == False or all(lst[i] <= lst[i + 1] for i in range(len(lst) - 1)))

    count = dict()
    for x in lst:
        Invariant(all(c <= 2 for c in count.values()))
        Invariant(all(k >= 0 for k in count.keys()))
        if x not in count: count[x] = 0
        count[x] += 1
        if count[x] > 2: return False
    
    # Surviving the loop means the duplicate half of the postcondition is already discharged,
    # so the returned comparison decides the ordering half alone.
    Assert(all(lst.count(x) <= 2 for x in lst))
    return lst == sorted(lst)