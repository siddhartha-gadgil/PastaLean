# CPython prints "2 1": r1 is grid[0], so the append is seen through grid; r2 is grid[1].
def main():
    grid = [[1], [2]]
    r1, r2 = grid
    r1.append(5)
    print(len(grid[0]), len(r2))


if __name__ == "__main__":
    main()
