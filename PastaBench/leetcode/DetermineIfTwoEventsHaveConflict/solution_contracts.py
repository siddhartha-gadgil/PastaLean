import random
import functools
import collections
import string
import math
import datetime
from typing import *
from functools import *
from collections import *
from itertools import *
from heapq import *
from bisect import *
from string import *
from operator import *
from math import *
from pastalean.contracts import *

def haveConflict(event1: List[str], event2: List[str]) -> bool:
    Requires(len(event1) >= 2)
    Requires(len(event2) >= 2)
    Requires(event1[0] <= event1[1])
    Requires(event2[0] <= event2[1])
    Ensures(Result() == (event1[0] <= event2[1] and event1[1] >= event2[0]))

    # The condition for two intervals [s1, e1] and [s2, e2] to NOT overlap is
    # e1 < s2 (the first ends before the second begins) OR
    # s1 > e2 (the first begins after the second ends).
    # This function returns the negation, which is true if they DO overlap.
    # The postcondition expresses this overlap condition directly using
    # De Morgan's laws: not (A or B) == (not A) and (not B).
    # not (e1 < s2) -> e1 >= s2
    # not (s1 > e2) -> s1 <= e2
    # So, overlap is (e1 >= s2 and s1 <= e2).
    return not (event1[0] > event2[1] or event1[1] < event2[0])