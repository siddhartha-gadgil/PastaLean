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

def addedInteger(nums1: List[int], nums2: List[int]) -> int:
    Requires(len(nums1) > 0)
    Requires(len(nums2) > 0)
    Ensures(Result() == min(nums2) - min(nums1))
    return min(nums2) - min(nums1)