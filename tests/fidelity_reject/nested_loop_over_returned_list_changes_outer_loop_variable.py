# A helper changes the element of an inner loop that walks the variable of an outer loop, over a list a call returned: the inner list is a copy with no place to be stored back, and only the loop generator sees it.
def stamp(d: dict[str, int], v: int) -> None:
    d["k"] = v


def make_grid() -> list[list[dict[str, int]]]:
    return [[{"k": 0}], [{"k": 1}, {"k": 2}]]


def main():
    grid = make_grid()
    for row in grid:
        for e in row:
            stamp(e, 7)
    print(grid[0][0]["k"], grid[1][0]["k"], grid[1][1]["k"])


if __name__ == "__main__":
    main()
