from pastalean.contracts import *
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

def missingNumber(arr: List[int]) -> int:
    """
    Finds the missing number in a list of integers that are part of an
    arithmetic progression. This implementation assumes that arr[0] and arr[-1]
    are the first and last terms of the complete progression, respectively,
    and that exactly one number is missing.
    """
    Requires(len(arr) >= 1)
    # This requires that the common difference of the arithmetic progression is an integer.
    # The length of the full sequence is len(arr) + 1.
    # The number of steps is (len(arr) + 1) - 1 = len(arr).
    # So, the total difference (arr[-1] - arr[0]) must be divisible by the number of steps.
    Requires((arr[-1] - arr[0]) % len(arr) == 0)
    # Direct spec: the result is the arithmetic-progression sum formula minus the observed sum.
    # (The previous `min(arr[0],arr[-1]) <= Result() <= max(...)` bound is false for arrays that
    # satisfy only the two Requires but are not a genuine progression, e.g. arr=[0,50,-99].)
    Ensures(Result() == (arr[0] + arr[-1]) * (len(arr) + 1) // 2 - sum(arr))
    return (arr[0] + arr[-1]) * (len(arr) + 1) // 2 - sum(arr)