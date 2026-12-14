# int() of text that is not an integer raises ValueError with CPython's message.
def describe(text: str) -> str:
    try:
        n = int(text)
    except ValueError as err:
        return str(err)
    return "ok " + str(n)


def main():
    texts = ["12", "abc", "", "1.5", " 7 ", "x1"]
    for i in range(len(texts)):
        print(i, describe(texts[i]))


if __name__ == "__main__":
    main()
