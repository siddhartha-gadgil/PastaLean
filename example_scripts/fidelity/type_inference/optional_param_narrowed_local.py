# A local that starts as a str default and is reassigned from an Optional[str] parameter under an is-not-None test.
from typing import Optional


def pick(encoding: Optional[str]) -> str:
    enc = "utf-8"
    if encoding is not None:
        enc = encoding
    return enc.upper() + ":" + str(len(enc))


def main():
    print(pick(None))
    print(pick("latin-1"))
    print(pick(""))
    print(pick("ascii"))


if __name__ == "__main__":
    main()
