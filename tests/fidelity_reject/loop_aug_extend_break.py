# CPython prints "2 1": `x += [9]` extends rows[0] in place before the loop leaves.
def main():
    rows = [[1], [2]]
    for x in rows:
        x += [9]
        break
    print(len(rows[0]), len(rows[1]))


if __name__ == "__main__":
    main()
