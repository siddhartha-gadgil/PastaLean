# A one-element tuple of affixes tests its one affix also where the string or the affix comes from a
# call that can raise, and in a statement whose result is not used.


def checked(s: str) -> str:
    if s == "":
        raise ValueError("empty string")
    return s


def is_python(name: str) -> bool:
    name.endswith((".py",))
    return checked(name).endswith((".py",))


def main():
    for name in ["a.py", "a.pyc", "py", ".py", "b.PY"]:
        print(name, checked(name).endswith((".py",)), checked(name).startswith((".",)))
        print(is_python(name))
    for word, prefix in [("a.py", "a"), ("a.pyc", "b"), ("py", "p"), (".py", ".")]:
        starts = word.startswith((checked(prefix),))
        print(word, prefix, starts)


if __name__ == "__main__":
    main()
