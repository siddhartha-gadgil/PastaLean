# int() and float() of valid text, with no handler anywhere, keep working.
def bump(text: str) -> int:
    return int(text) + 1


def scale(text: str) -> float:
    return float(text) * 2


def main():
    print(bump("42"))
    print(scale("2.5"))


if __name__ == "__main__":
    main()
