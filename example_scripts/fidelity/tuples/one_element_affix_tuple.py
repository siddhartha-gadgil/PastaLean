# A one-element tuple of affixes tests its one affix, for `endswith` and `startswith` alike.


def is_python(name: str) -> bool:
    return name.endswith((".py",))


def is_flag(arg: str, prefix: str) -> bool:
    return arg.startswith((prefix,))


def main():
    for name in ["a.py", "a.pyc", "py", ".py", "b.PY"]:
        print(name, is_python(name))
    for arg, prefix in [("--strict", "--"), ("-s", "--"), ("--", "--"), ("abc", "a")]:
        print(arg, prefix, is_flag(arg, prefix))


if __name__ == "__main__":
    main()
