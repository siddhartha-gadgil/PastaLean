import re

# `pattern.sub(f, s)` with a FUNCTION replacement, the shape CPython's json/encoder.py uses. The
# callback is never called by name, so its parameter type comes from the `.group(...)` it performs.
ESCAPE = re.compile(r'[\\"]')
REPL = {'\\': '\\\\', '"': '\\"'}

WORD = re.compile(r"(\w+)-(\w+)")


def escape_char(match) -> str:  # unannotated: inferred `re.Match` from `match.group(...)`
    return REPL[match.group(0)]


def swap(match: re.Match) -> str:  # annotated with the dotted library class name
    return match.group(2) + "_" + match.group(1)


def shout(match) -> str:
    return match.group(0).upper()


def first_group(match):  # returns the Group itself, not a str
    return match.group(1)


def main() -> None:
    print(ESCAPE.sub(escape_char, 'a"b\\c'))
    print(WORD.sub(swap, "left-right and up-down"))
    print(re.sub(r"\b\w{4}\b", shout, "this is a fine test"))
    # A string replacement must keep working alongside the callable one.
    print(WORD.sub(r"\2|\1", "alpha-beta"), WORD.sub(swap, "alpha-beta", 0))
    print(WORD.sub(first_group, "one-two three-four"))


if __name__ == "__main__":
    main()
