# `del grid[i][j]` is rejected with a message instead of silently doing nothing.
def main():
    grid = [[1, 2, 3], [4, 5, 6]]
    del grid[0][1]
    print(grid)


if __name__ == "__main__":
    main()
