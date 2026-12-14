# `dict(pairs, key=value)` (a positional argument and keywords together) is rejected with a message.
def with_extra(pairs: list[tuple[str, int]]) -> dict[str, int]:
    return dict(pairs, extra=1)


def main():
    print(len(with_extra([("a", 1)])))


if __name__ == "__main__":
    main()
