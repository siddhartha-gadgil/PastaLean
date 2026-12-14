# CPython prints "3": grid[1].append(cell) stores cell itself, so z[1] is cell and sees the last append.
def main():
    grid = [[[1]], [[2]]]
    row = grid[0]
    cell = row[0]
    cell.append(5)
    grid[1].append(cell)
    row[0] = cell
    grid[0] = row
    z = grid[1]
    cell.append(9)
    print(len(z[1]))


if __name__ == "__main__":
    main()
