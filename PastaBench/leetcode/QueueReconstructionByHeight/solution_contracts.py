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


def reconstructQueue(people: List[List[int]]) -> List[List[int]]:
    """
    Reconstructs a queue based on people's heights and the number of
    taller or equal people in front of them.
    Each person is a pair [h, k], where h is height and k is the count of
    people in front with height >= h.
    """
    Requires(all(len(p) == 2 for p in people))
    Requires(all(p[0] >= 0 and p[1] >= 0 for p in people))

    # The result is a permutation of the input.
    Ensures(len(Result()) == len(people))
    # This is a bit complex to state with basic types, but `Result()` should contain the same elements as `people`.

    # The core property: for each person `p` at index `i` in the result,
    # its `k`-value (`p[1]`) must equal the number of people before it
    # who are at least as tall.
    Ensures(
        all(
            p[1] == sum(1 for j in range(i) if Result()[j][0] >= p[0])
            for i, p in enumerate(Result())
        )
    )

    # Sort by height descending, then by k-value ascending.
    # This places taller people first. For people of the same height,
    # those with fewer people in front come first.
    people.sort(key=lambda x: (-x[0], x[1]))

    ans = []
    for p in people:
        # INVARIANT: `ans` is a correctly reconstructed queue for the people processed so far.
        # That is, for any person `p_ans` in `ans`, its `k`-value is satisfied
        # with respect to the other people currently in `ans`.
        Invariant(
            all(
                p_ans[1] == sum(1 for j in range(k) if ans[j][0] >= p_ans[0])
                for k, p_ans in enumerate(ans)
            )
        )

        # INVARIANT: The insertion index `p[1]` is valid.
        # Because we process people from tallest to shortest, everyone already in `ans`
        # has a height greater than or equal to `p[0]`. The value `p[1]` is the
        # count of such people that must be in front of `p`. Since there are `len(ans)`
        # such people in total in `ans`, `p[1]` must be a valid insertion index.
        Invariant(0 <= p[1])
        Invariant(p[1] <= len(ans))

        # INVARIANT: The size of `ans` is bounded by the number of people.
        Invariant(0 <= len(ans))
        Invariant(len(ans) < len(people))

        ans.insert(p[1], p)

    # After the loop, the invariant holds for the complete list.
    Assert(len(ans) == len(people))
    Assert(
        all(
            p[1] == sum(1 for j in range(i) if ans[j][0] >= p[0])
            for i, p in enumerate(ans)
        )
    )
    return ans