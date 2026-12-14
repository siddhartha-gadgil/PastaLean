# A str that holds a newline is still a str: len counts its characters.
def main():
    s = "\n"
    print(len(s))
    print(len("ab"))


if __name__ == "__main__":
    main()
