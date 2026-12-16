# A planted case: wrong_sum.expected says 31 where the program prints 30, so `test_fidelity.py --planted` must report
# this case as failing. It shows that the output comparison guarding the real cases can fail.
def sum_of_squares(n: int) -> int:
    total = 0
    for i in range(n):
        total += i * i
    return total


def main():
    print(f"sum of squares below 5: {sum_of_squares(5)}")
    print(sorted([3, -1, 2]))


if __name__ == "__main__":
    main()
