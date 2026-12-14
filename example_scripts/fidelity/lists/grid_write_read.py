# Reads and writes through two subscripts of a nested list literal.
def accumulate() -> int:
    g = [[0, 0], [1, 2], [3, 4]]
    total = 0
    for i in range(len(g)):
        g[i][0] = g[i][0] + g[i][1]
        total = total + g[i][0]
    return total


def main():
    print(accumulate())


if __name__ == "__main__":
    main()
