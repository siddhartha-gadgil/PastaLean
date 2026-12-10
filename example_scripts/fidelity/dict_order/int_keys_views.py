# Integer keys come back from keys() and values() in insertion order, not in sorted or bucket order.
def main():
    d: dict[int, str] = {}
    for n in [8, 0, 16, 1, 0]:
        d[n] = "v" + str(n)
    print(list(d.keys()))
    print(list(d.values()))


if __name__ == "__main__":
    main()
