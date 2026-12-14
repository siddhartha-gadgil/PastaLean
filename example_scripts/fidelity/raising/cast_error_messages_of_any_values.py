# int() of a value held as Any raises CPython's TypeError and ValueError messages.
from typing import Any, Optional


def to_int(x: Any) -> int:
    return int(x)


def int_message(x: Optional[str]) -> str:
    try:
        n = to_int(x)
    except TypeError as err:
        return str(err)
    except ValueError as err:
        return str(err)
    return "ok " + str(n)


def main():
    print(int_message(None))
    print(int_message("x"))
    print(int_message("12"))


if __name__ == "__main__":
    main()
