# Only `outer` is imported; the `inner` it calls stays inside its module.
from helper import outer


def main():
    for n in [0, 3, 10, -2]:
        print(outer(n))


if __name__ == "__main__":
    main()
