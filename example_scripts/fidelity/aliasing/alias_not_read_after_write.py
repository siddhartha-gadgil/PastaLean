# A write through one name is exact when the other name is rebound or never read afterward.
def main():
    a = [1, 2]
    b = a
    b.append(3)
    a = [0]
    c = [5]
    d = c
    d.append(6)
    print(len(a), len(b), len(d))


if __name__ == "__main__":
    main()
