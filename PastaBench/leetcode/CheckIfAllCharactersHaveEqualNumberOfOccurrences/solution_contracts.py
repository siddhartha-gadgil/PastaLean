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

def areOccurrencesEqual(s: str) -> bool:
    Ensures(Result() == (len(set(Counter(s).values())) == 1))
    return len(set(Counter(s).values())) == 1