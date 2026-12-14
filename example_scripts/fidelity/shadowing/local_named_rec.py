# A local variable named rec, which Lean reads as the start of a recursive let.
def pick(n: int) -> int:
    rec = n + 1
    return rec * 2


def main():
    for n in range(4):
        print(n, pick(n))


if __name__ == "__main__":
    main()
