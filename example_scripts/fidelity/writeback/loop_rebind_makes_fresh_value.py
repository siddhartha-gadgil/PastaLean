# Rebinding the loop variable to a copy first means the container is not touched, with and without a helper.
def push(xs: list[int], v: int) -> None:
    xs.append(v)


def main():
    rows: list[list[int]] = []
    rows.append([1])
    rows.append([2, 3])
    for w in rows:
        w = list(w)
        w.append(9)
    print(len(rows[0]), len(rows[1]))
    for w in rows:
        w = list(w)
        push(w, 9)
    print(len(rows[0]), len(rows[1]))


if __name__ == "__main__":
    main()
