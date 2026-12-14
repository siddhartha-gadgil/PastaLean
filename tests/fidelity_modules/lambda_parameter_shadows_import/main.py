# Inside the lambda, its parameter `double` hides the imported function of the same name.
from ops import double


def main():
    for n in [1, 4, -2]:
        tenfold = lambda double: double * 10
        print(tenfold(n), double(n))


if __name__ == "__main__":
    main()
