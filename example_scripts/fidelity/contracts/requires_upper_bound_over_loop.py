# A contract with an upper bound in Requires over a function that loops with a tuple swap.
from contracts import *


def growth_term(n: int) -> int:
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def check_growth_term(n: int) -> int:
    Requires(n >= 0 and n <= 30)
    Ensures(Result() >= 0)
    return growth_term(n)


def main():
    steps = [0, 1, 2, 3, 10, 20, 30, 7]
    for i in range(len(steps)):
        print(i, growth_term(steps[i]))


if __name__ == "__main__":
    main()
