# `total` must call the module's own `sum`, not the builtin.
from metrics import total


def main():
    print(total([1, 2, 3]))
    print(total([]))
    print(total([5]))
    print(total([4, 4, 4, 4]))


if __name__ == "__main__":
    main()
