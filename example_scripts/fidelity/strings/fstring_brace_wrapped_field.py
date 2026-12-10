# A replacement field wrapped in doubled braces, and followed by the field again.
def wrapped(x: str) -> str:
    return f"{{{x}}}" + f"{{{x}}}{x}"


def main():
    for x in ["v", "", "ab"]:
        print(wrapped(x))


if __name__ == "__main__":
    main()
