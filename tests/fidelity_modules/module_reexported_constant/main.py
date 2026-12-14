# `LIMIT` comes from `limits`, which imported it from `base_limits`.
from limits import LIMIT, scaled


def main():
    print(LIMIT)
    print(scaled(3))
    print(scaled(LIMIT))


if __name__ == "__main__":
    main()
