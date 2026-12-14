# `best` must use the `score` that its module imported after defining its own.
from scoring import best


def main():
    print(best([1, 2, 5]))
    print(best([-4, 0, 3]))
    print(best([2]))
    print(best([3, 1]))


if __name__ == "__main__":
    main()
