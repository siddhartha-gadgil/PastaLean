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

def findGCD(nums: List[int]) -> int:
    Requires(len(nums) > 0)
    Ensures(Result() == gcd(max(nums), min(nums)))
    return gcd(max(nums), min(nums))