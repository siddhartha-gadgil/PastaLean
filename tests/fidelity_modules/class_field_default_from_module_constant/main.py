# The field `WIDTH` of `Box` starts as the module constant `WIDTH`.
from units import Box


def main():
    narrow = Box(3)
    print(narrow.area())
    tall = Box(10)
    print(tall.area())


if __name__ == "__main__":
    main()
