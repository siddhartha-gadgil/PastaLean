# The function it calls imports `g` and then defines its own `g`, which is the one it uses.
from tools import pick


def main():
    print(pick(1))
    print(pick(-4))
    print(pick(10))


if __name__ == "__main__":
    main()
