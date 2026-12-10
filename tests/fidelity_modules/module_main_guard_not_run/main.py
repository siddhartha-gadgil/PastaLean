# Only the `main` of this file runs; the guard of `helper` does not.
from helper import double


def main():
    print(double(5))
    print(double(-3))


if __name__ == "__main__":
    main()
