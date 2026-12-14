# Doubled braces with no replacement field lower to plain string literals.
def edges() -> str:
    return f"{{" + "|" + f"}}" + "|" + f"{{}}" + "|" + f"a{{b"


def main():
    print(f"${{NAME}}")
    print(edges())


if __name__ == "__main__":
    main()
