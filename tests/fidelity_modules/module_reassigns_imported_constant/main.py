# Reads the limit from the module that defines it, and uses the module that raised its own copy.
from limits_base import LIMIT as BASE_LIMIT
from tuning import tuned


def main():
    print(BASE_LIMIT)
    print(tuned(1))
    print(tuned(-200))


if __name__ == "__main__":
    main()
