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


def numberOfMatches(n: int) -> int:
    Requires(n >= 1)
    Ensures(Result() == n - 1)
    return n - 1