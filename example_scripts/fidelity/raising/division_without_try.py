# Floor division and remainder with no handler anywhere, including a negative operand.
def mix(n: int) -> int:
    return n // 2 + n % 3


def main():
    total = 0
    for n in [7, 8, 9, -7]:
        total += mix(n)
    print(total)


if __name__ == "__main__":
    main()
