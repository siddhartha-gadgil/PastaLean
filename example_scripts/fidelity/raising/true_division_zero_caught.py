# True division by zero raises ZeroDivisionError, so the handler must run.
def ratio(total: int, parts: int) -> float:
    try:
        return total / parts
    except ZeroDivisionError:
        return -1.0


def main():
    totals = [100, 100, 7, 0]
    parts = [4, 0, 2, 0]
    for i in range(len(totals)):
        print(i, ratio(totals[i], parts[i]))


if __name__ == "__main__":
    main()
