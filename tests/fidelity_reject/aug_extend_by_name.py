# CPython prints "2": `grid[0] += extra` extends the list that row also names.
def main():
    grid = [[1]]
    row = grid[0]
    extra = [2]
    grid[0] += extra
    print(len(row))


if __name__ == "__main__":
    main()
