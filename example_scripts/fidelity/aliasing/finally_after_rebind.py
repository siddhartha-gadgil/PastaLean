# A name made out of date and then rebound in a try body is up to date after the finally block.
def regrow(n: int) -> None:
    a = [n]
    b = a
    try:
        b.append(n + 1)
        a = [0, 0, n]
    finally:
        print("finally", len(b))
    print(len(a), a[2], len(b), b[1])


def main():
    for n in [1, 5, 9]:
        regrow(n)


if __name__ == "__main__":
    main()
