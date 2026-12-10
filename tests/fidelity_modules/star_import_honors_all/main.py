# A star import of a module with a literal `__all__`: `max` here is still the builtin.
from picks import *


def main():
    rows = [[3, 9, 4], [5], [-2, 7, 0, 7]]
    for i in range(len(rows)):
        print(max(rows[i]), headroom(rows[i]))


if __name__ == "__main__":
    main()
