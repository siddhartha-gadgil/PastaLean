# The module computes `LARGEST` with the builtin `max` and only then shadows `max`.
from stats import LARGEST, spread


def main():
    print(LARGEST)
    print(spread([1, 2]))
    print(spread([]))
    print(spread([7, 7, 7, 7]))


if __name__ == "__main__":
    main()
