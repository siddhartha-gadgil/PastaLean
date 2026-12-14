# `d.update(**mapping)` is rejected with a message instead of being mistranslated.
def main():
    totals = {"a": 1}
    extra = {"b": 2}
    totals.update(**extra)
    print(len(totals))


if __name__ == "__main__":
    main()
