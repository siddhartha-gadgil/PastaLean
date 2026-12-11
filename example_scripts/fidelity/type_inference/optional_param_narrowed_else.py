# A local assigned from an Optional[str] parameter in the else branch of an is-None test.
from typing import Optional


def pick(encoding: Optional[str]) -> str:
    if encoding is None:
        enc = "utf-8"
    else:
        enc = encoding
    return enc.upper() + ":" + str(len(enc))


def main():
    print(pick(None))
    print(pick("latin-1"))
    print(pick(""))
    print(pick("ascii"))


if __name__ == "__main__":
    main()
