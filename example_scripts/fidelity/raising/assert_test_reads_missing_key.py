# An assert whose test reads a missing key, under a KeyError handler, matches CPython.
from typing import Dict


def mode_checked(config: Dict[str, str]) -> str:
    try:
        assert config["mode"] == "fast"
    except KeyError:
        pass
    return "checked"


def main():
    print(mode_checked({"mode": "fast"}))
    print(mode_checked({}))
    print(mode_checked({"level": "x"}))


if __name__ == "__main__":
    main()
