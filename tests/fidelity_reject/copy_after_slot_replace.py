# CPython prints "2": work[1] and xs[1] are one list, also after xs[0] is replaced.
def main():
    xs = [[1], [2]]
    work = xs[:]
    xs[0] = [9]
    xs[1].append(5)
    print(len(work[1]))


if __name__ == "__main__":
    main()
