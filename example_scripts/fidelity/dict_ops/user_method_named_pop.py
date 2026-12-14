# A class's own two-argument `pop` method is an ordinary method call, not a dict pop.
class Tally:
    def __init__(self) -> None:
        self.total = 0

    def pop(self, a: int, b: int) -> None:
        self.total = self.total + a + b


def main():
    t = Tally()
    t.pop(1, 2)
    t.pop(3, 4)
    print(t.total)


if __name__ == "__main__":
    main()
