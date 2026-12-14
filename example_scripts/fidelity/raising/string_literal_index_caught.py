# A string literal indexed past either end inside a try raises IndexError; the handler must run.
def peek(i: int) -> str:
    try:
        return "abc"[i]
    except IndexError:
        return "oob"


def main():
    for i in [0, 2, 3, -1, -3, -4, 5]:
        print(i, peek(i))


if __name__ == "__main__":
    main()
