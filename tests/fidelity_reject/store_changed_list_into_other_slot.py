# CPython prints "3": row, grid[0] and grid[1] are one list, so both appends are seen through row.
def main():
    grid = [[1], [2]]
    row = grid[0]
    row.append(5)
    grid[1] = row
    grid[1].append(9)
    print(len(row))


if __name__ == "__main__":
    main()
