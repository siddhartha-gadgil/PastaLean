# Zip loops that only read their members, over plain names and over a call.
def main():
    xs: list[int] = [1, 2, 3]
    ys: list[int] = [10, 20, 30]
    total = 0
    for a, b in zip(xs, ys):
        total += a * b
    print(total)
    total = 0
    for a, b in zip(sorted(xs, reverse=True), ys):
        total += a * b
    print(total)


if __name__ == "__main__":
    main()
