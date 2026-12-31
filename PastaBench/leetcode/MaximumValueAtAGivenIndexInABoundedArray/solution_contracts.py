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

def maxValue(n: int, index: int, maxSum: int) -> int:
    Requires(n > 0)
    Requires(0 <= index)
    Requires(index < n)
    # The minimum possible sum of an array of n positive integers is n (all 1s).
    Requires(maxSum >= n)

    # This helper function calculates the sum of a sequence of length cnt,
    # starting at x and decreasing by 1, with values floored at 1.
    # It represents the sum of one side of the 'pyramid' array.
    def sum(x: int, cnt: int) -> int:
        Requires(x >= 0)
        Requires(cnt >= 0)
        # The sum of cnt integers, each of which is at least 1, must be at least cnt.
        Ensures(Result() >= cnt)
        return (x + x - cnt + 1) * cnt // 2 if x >= cnt else (x + 1) * x // 2 + cnt - x

    # The result must be at least 1, since all array elements must be positive.
    Ensures(Result() >= 1)
    # The total array sum for the returned value must not exceed maxSum.
    Ensures(sum(Result() - 1, index) + sum(Result(), n - index) <= maxSum)
    # The returned value must be maximal: either it's maxSum itself, or the
    # next integer value would cause the sum to exceed the constraint.
    Ensures(Result() == maxSum or sum(Result(), index) + sum(Result() + 1, n - index) > maxSum)

    left, right = (1, maxSum)
    while left < right:
        # Invariants for the binary search.
        Invariant(1 <= left)
        Invariant(left <= right)
        Invariant(right <= maxSum)
        # The core invariant: `left` is always a feasible solution candidate.
        Invariant(sum(left - 1, index) + sum(left, n - index) <= maxSum)
        # The search space `right - left` shrinks each iteration.
        Decreases(right - left)

        mid = left + right + 1 >> 1
        if sum(mid - 1, index) + sum(mid, n - index) <= maxSum:
            # `mid` is a possible answer. Since we seek the maximum, we record
            # it and try for a larger one.
            left = mid
        else:
            # `mid` is too large.
            right = mid - 1
    return left