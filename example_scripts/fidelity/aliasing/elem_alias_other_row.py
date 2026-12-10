# An element alias stays exact while the write goes to a different element of the container.
def main():
    grid = [[1], [2]]
    first = grid[0]
    grid[1].append(5)
    print(len(first), len(grid[0]), len(grid[1]))


if __name__ == "__main__":
    main()
