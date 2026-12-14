# Two enumerate loops in one function that both change the element they visit.
def main():
    a: list[list[int]] = [[1], [2]]
    for i, e in enumerate(a):
        e.append(i)
    for j, f in enumerate(a):
        f.append(j * 10)
    print(a[0], a[1])


if __name__ == "__main__":
    main()
