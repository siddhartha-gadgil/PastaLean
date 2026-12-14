# The case and classification methods on plain ASCII text, where every runtime agrees: a guard that the
# Unicode-aware versions keep the ASCII behavior.
def case_row(s: str) -> str:
    return "|".join([s.lower(), s.upper(), s.casefold(), s.title(), s.capitalize(), s.swapcase()])


def main():
    texts = ["Hello World", "abc123", "MIXED case", "it's", "A-1_b", ""]
    for i in range(len(texts)):
        print(i, case_row(texts[i]))
    kinds = ["abc", "ABC", "123", "abc123", "a b", "", "12.5", "-3", "0"]
    for i in range(len(kinds)):
        print(i, kinds[i].isalpha(), kinds[i].isalnum(), kinds[i].isdigit(), kinds[i].isdecimal(), kinds[i].isnumeric())
    cased = ["abc", "ABC", "Abc", "abc123", "123", "", "a b", "A B"]
    for i in range(len(cased)):
        print(i, cased[i].islower(), cased[i].isupper())


if __name__ == "__main__":
    main()
