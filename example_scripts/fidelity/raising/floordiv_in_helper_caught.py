# The division is in a helper and the handler is in its caller.
def ratio(total: int, parts: int) -> int:
    return total // parts


def safe_ratio(total: int, parts: int) -> int:
    try:
        return ratio(total, parts)
    except ZeroDivisionError:
        return -1


def main():
    for parts in [4, 0, 3]:
        print(parts, safe_ratio(100, parts))


if __name__ == "__main__":
    main()
