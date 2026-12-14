# A parameter named rec, reassigned in the body and passed by position and by keyword.
def triple(rec: int) -> int:
    rec = rec * 3
    return rec


def main():
    for n in [0, 1, -2, 7]:
        print(n, triple(n), triple(rec=n))
    print(triple(rec=5))


if __name__ == "__main__":
    main()
