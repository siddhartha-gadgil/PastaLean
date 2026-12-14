# Storing an element alias back into its container brings the container up to date again.
def main():
    grid = []
    grid.append([1, 2])
    grid.append([3, 4])
    row = grid[1]
    row[0] = 9
    grid[1] = row
    print(grid[0][0], grid[1][0], grid[1][1], row[0])


if __name__ == "__main__":
    main()
