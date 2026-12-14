# CPython prints "2 2": the slice copy shares its elements. A deep value copy prints "1 2".
def main():
    xs = [[1], [2]]
    work = xs[:]
    work[0].append(10)
    print(len(xs[0]), len(work[0]))


if __name__ == "__main__":
    main()
