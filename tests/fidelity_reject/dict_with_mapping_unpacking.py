# `dict(**mapping)` is rejected with a message instead of being mistranslated.
def copy_with_unpacking(extra: dict[str, int]) -> dict[str, int]:
    return dict(**extra)


def main():
    print(len(copy_with_unpacking({"a": 1})))


if __name__ == "__main__":
    main()
