# A tuple of strings written inline as a loop or generator source yields its members whole.
from typing import List


def collect_inline() -> List[str]:
    out: List[str] = []
    for s in ("alpha", "beta", "gamma"):
        out.append(s)
    return out


def has_extension(name: str) -> bool:
    return any(name.endswith(s) for s in (".py", ".json"))


def has_extension_of_three(name: str) -> bool:
    return any(name.endswith(s) for s in (".py", ".toml", ".json"))


def has_flag_prefix(arg: str) -> bool:
    return any(arg.startswith(s) for s in ("--no-", "--skip-"))


def main():
    print(collect_inline())
    names = ["a.py", "a.json", "a.toml", "a.on", "a.s", "a.cfg", "py", ""]
    for name in names:
        print("[" + name + "]", has_extension(name), has_extension_of_three(name))
    args = ["--no-x", "--skip-y", "--s", "--", "-", "x", ""]
    for arg in args:
        print("[" + arg + "]", has_flag_prefix(arg))


if __name__ == "__main__":
    main()
