# float() of text that is not a number raises ValueError, so the handler must run.
def parse_amount(text: str) -> float:
    try:
        return float(text)
    except ValueError:
        return -1.0


def main():
    texts = ["1.5", " 2 ", "1e3", "abc", "", "inf", "-0.25", "3."]
    for i in range(len(texts)):
        print(i, parse_amount(texts[i]))


if __name__ == "__main__":
    main()
