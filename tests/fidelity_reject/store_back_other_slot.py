# CPython prints "2 2": grid[1] = row puts the changed grid[0] into slot 1 too, and grid[0] is changed.
def main():
    grid = [[1], [2]]
    row = grid[0]
    row.append(5)
    grid[1] = row
    print(len(grid[0]), len(grid[1]))


if __name__ == "__main__":
    main()
