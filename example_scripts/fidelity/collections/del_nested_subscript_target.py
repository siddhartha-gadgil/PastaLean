# `del grid[i][j]` removes the item from the inner list, and the outer list keeps its rows.
def main():
    grid = [[1, 2, 3], [4, 5, 6]]
    del grid[0][1]
    print(grid)


if __name__ == "__main__":
    main()
