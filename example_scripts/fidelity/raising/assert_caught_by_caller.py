# A failing assert raises AssertionError in a helper, and the caller's handler must run.
def split_budget(total: int, teams: int) -> int:
    assert teams != 0, "no teams"
    return total // teams


def safe_split(total: int, teams: int) -> int:
    try:
        return split_budget(total, teams)
    except AssertionError:
        return -1


def main():
    totals = [100, 100, 0, 999, 7, 50, 1000, 12]
    teams = [4, 0, 3, 0, 2, 5, 0, 12]
    for i in range(len(totals)):
        print(i, safe_split(totals[i], teams[i]))


if __name__ == "__main__":
    main()
