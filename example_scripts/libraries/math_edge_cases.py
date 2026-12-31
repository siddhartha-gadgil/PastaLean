"""`math` members whose answer a double cannot carry.

CPython takes the logarithm of an int from its bit length rather than through `float(n)`, and hands
an int argument of `floor`/`ceil`/`trunc` straight back, so all of these stay exact well past the
largest double. The two-argument `math.log(x, base)` is `log x / log base`, which is why
`log(10**400, 10)` is not quite 400.
"""

import math


def log_family():
    print(math.log(8, 2), math.log(100, 10), math.log(8))
    print(math.log2(2 ** 1024), math.log2(2 ** 1023), math.log2(3 * 2 ** 1070))
    print(math.log10(10 ** 400), math.log(10 ** 400, 10))
    print(math.log(2 ** 2000), math.log(2 ** 1024))
    print(math.log(1.5, 2.5), math.log2(0.5), math.log10(0.001))


def nested():
    print(math.log(math.log(10000), 2))
    print(math.log(64, math.log(10)))
    print(math.log2(math.log(10 ** 400)))
    print(math.log(math.log2(1024), math.log10(1000)))
    print(math.log(math.log(math.log(10 ** 100))))


def rounding():
    big = 10 ** 23
    print(math.floor(big), math.ceil(big), math.trunc(big))
    huge = 10 ** 400
    print(math.floor(huge) == huge, math.ceil(huge) == huge, math.trunc(huge) == huge)
    print(math.floor(-3.5), math.ceil(-3.5), math.trunc(-3.5))
    print(math.floor(7 / 2), math.ceil(7 / 2), math.trunc(-7 / 2))


def main():
    log_family()
    nested()
    rounding()


if __name__ == "__main__":
    main()
