# CPython prints "2": attach stores grid[0][0] itself in grid[1], so grid[1][1] is cell.
def attach(log: list[list[int]], src: list[int]) -> None:
    log.append(src)


def main():
    grid = [[[1]], [[2]]]
    attach(grid[1], src=grid[0][0])
    cell = grid[0][0]
    cell.append(5)
    print(len(grid[1][1]))


if __name__ == "__main__":
    main()
