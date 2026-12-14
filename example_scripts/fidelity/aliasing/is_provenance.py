# `is` is decided by where each name came from: an alias is the same object, a copy never is.
def main():
    for n in [1, 4, 7]:
        xs = [n, n + 1]
        ys = xs
        zs = xs[:]
        ws = list(xs)
        a = 1 if ys is xs else 0
        b = 1 if zs is xs else 0
        c = 1 if ws is xs else 0
        d = 1 if xs is xs else 0
        e = 1 if zs is not xs else 0
        print(a, b, c, d, e)


if __name__ == "__main__":
    main()
