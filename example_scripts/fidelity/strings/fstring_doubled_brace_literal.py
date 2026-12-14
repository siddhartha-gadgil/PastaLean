# An f-string with doubled braces beside a replacement field prints literal braces.
def with_placeholder(x: str) -> str:
    return f"{x}-${{NAME}}"


def main():
    for x in ["a", "", "bc"]:
        print(with_placeholder(x))


if __name__ == "__main__":
    main()
