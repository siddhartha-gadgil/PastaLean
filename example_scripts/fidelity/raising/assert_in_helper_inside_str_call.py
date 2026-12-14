# An assert in a helper called inside str(), under an AssertionError handler, matches CPython.
from typing import List


def first_name(names: List[str]) -> str:
    assert len(names) > 0
    return names[0] if names else "none"


def leader(names: List[str]) -> str:
    try:
        return str(first_name(names))
    except AssertionError:
        return "none"


def main():
    print(leader(["ann", "bo"]))
    print(leader([]))
    print(leader(["cy"]))


if __name__ == "__main__":
    main()
