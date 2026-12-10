# Floor division and remainder by zero raise ZeroDivisionError, so the handlers must run.
def per_seat(total: int, seats: int) -> int:
    try:
        return total // seats
    except ZeroDivisionError:
        return -1


def leftover(total: int, seats: int) -> int:
    try:
        return total % seats
    except ZeroDivisionError:
        return -2


def main():
    totals = [100, 100, 0, 999, 7, 50, 1000, 12]
    seats = [4, 0, 3, 0, 2, 5, 0, 12]
    for i in range(len(totals)):
        print(i, per_seat(totals[i], seats[i]), leftover(totals[i], seats[i]))


if __name__ == "__main__":
    main()
