# CPython prints "10 10 10": the loop writes into dicts that xs and work share. A deep value copy prints "1 2 10".
def main():
    xs = [{"k": 1}, {"k": 2}]
    work = xs[:]
    for f in work:
        f["k"] = 10
    print(xs[0]["k"], xs[1]["k"], work[0]["k"])


if __name__ == "__main__":
    main()
