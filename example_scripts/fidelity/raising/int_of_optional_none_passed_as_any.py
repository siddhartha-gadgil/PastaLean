# None in an Optional[str] passed on to an Any parameter makes int() raise TypeError in the helper.
from typing import Any, Optional


def to_int(x: Any) -> int:
    return int(x)


def forward(x: Optional[str]) -> int:
    return to_int(x)


def code(x: Optional[str]) -> int:
    try:
        return forward(x)
    except TypeError:
        return -2
    except ValueError:
        return -1


def main():
    print(code(None))
    print(code("12"))
    print(code("x"))


if __name__ == "__main__":
    main()
