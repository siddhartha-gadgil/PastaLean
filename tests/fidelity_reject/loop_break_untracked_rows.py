# CPython prints "2 1": the loop changes rows[0] before it leaves early. The list comes from a call, so
# only the loop generator sees that the change is lost.
def make() -> list[list[int]]:
    return [[1], [2], [3]]


def main():
    rows = make()
    for row in rows:
        row.append(0)
        if len(row) > 1:
            break
    print(len(rows[0]), len(rows[1]))


if __name__ == "__main__":
    main()
