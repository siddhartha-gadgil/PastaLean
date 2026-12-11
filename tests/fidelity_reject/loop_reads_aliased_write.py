# CPython prints "1" and then "9": the loop reads grid[1] after g2[1] replaced it.
def main():
    grid = [[1], [2]]
    g2 = grid
    for row in grid:
        print(row[0])
        g2[1] = [9]


if __name__ == "__main__":
    main()
