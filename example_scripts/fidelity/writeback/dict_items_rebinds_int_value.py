# Adding to the int value variable of a loop over dict items changes a local, not the dict.
def main():
    counts: dict[str, int] = {}
    counts["a"] = 1
    counts["b"] = 2
    total = 0
    for key, v in counts.items():
        v += 5
        total += v
    print(total, counts["a"], counts["b"])


if __name__ == "__main__":
    main()
