# Reading through an alias or an element alias never changes what the other name sees.
def main():
    grid = [[1, 2], [3, 4]]
    row = grid[0]
    total = row[0] + row[1]
    view = grid
    print(total, len(view), view[1][1], row[1])


if __name__ == "__main__":
    main()
