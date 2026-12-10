# A constant imported by name, and a parameter that has the same name and hides it.
from units import add, scale, BASE


def shifted(BASE: int) -> int:
    return BASE + 2


def main():
    doubled = scale([1, 2, 3], 2)
    print(add(BASE, doubled[0]))
    print(add(BASE, doubled[2]))
    tripled = scale([BASE], 3)
    print(tripled[0])
    print(shifted(5))


if __name__ == "__main__":
    main()
