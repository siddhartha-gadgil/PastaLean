# math.log, math.log2 and math.log10 of ints too large for a float.
import math


def int_power(base: int, k: int) -> int:
    n = 1
    for i in range(k):
        n = n * base
    return n


def main():
    print(math.log(int_power(2, 100), 2))
    print(math.log(int_power(2, 1024)))
    print(math.log(int_power(2, 1024), 2))
    print(math.log2(int_power(2, 1024)))
    print(math.log(int_power(10, 400)))
    print(math.log(int_power(10, 400), 10))
    print(math.log(int_power(7, 400)))


if __name__ == "__main__":
    main()
