# A loop over one row of a list of lists reads that row while another row is changed.
def main():
    for n in [1, 2, 3]:
        grid = []
        grid.append([n, n + 1])
        grid.append([n * 10])
        row = grid[1]
        for x in grid[0]:
            row.append(x)
        print(len(row), row[0], row[1], row[2])


if __name__ == "__main__":
    main()
