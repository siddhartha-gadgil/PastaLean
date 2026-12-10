# A set that grows past a table resize still iterates small ints in ascending order.
def main():
    s = {0}
    for n in range(1, 10):
        s.add(n)
    out = []
    for x in s:
        out.append(str(x))
    print(",".join(out))


if __name__ == "__main__":
    main()
