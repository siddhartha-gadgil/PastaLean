# Two separately built dicts are two objects even when they are equal.
def main():
    a = {"k": 1}
    b = {"k": 1}
    print(1 if a is b else 0, 1 if a is not b else 0)


if __name__ == "__main__":
    main()
