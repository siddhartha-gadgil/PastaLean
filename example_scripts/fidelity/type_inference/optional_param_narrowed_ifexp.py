# A local assigned from an Optional[str] parameter in a conditional expression guarded by an is-not-None test.
from typing import Optional


def pick(encoding: Optional[str]) -> str:
    enc = encoding if encoding is not None else "utf-8"
    return enc.upper() + ":" + str(len(enc))


def main():
    print(pick(None))
    print(pick("latin-1"))
    print(pick(""))
    print(pick("ascii"))


if __name__ == "__main__":
    main()
