# A function that returns only from inside a loop and writes its dict parameter through a chained assignment.
def first_long_key(cache: dict[str, int], keys: list[str]) -> str:
    for k in keys:
        n = cache[k] = len(k)
        if n > 2:
            return k


def main():
    cache: dict[str, int] = {}
    print(first_long_key(cache, ["ab", "abc", "abcd"]))
    print(first_long_key(cache, ["xy", "wxyz"]))


if __name__ == "__main__":
    main()
