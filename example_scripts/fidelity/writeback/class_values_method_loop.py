# A loop over a class's own values() method is an ordinary loop, not a walk over a dict.
class Bag:
    def __init__(self, rows: list[list[int]]):
        self.rows = rows

    def values(self) -> list[list[int]]:
        return [list(r) for r in self.rows]


def main():
    b = Bag([[1], [2, 3]])
    for v in b.values():
        v.append(0)
        print(len(v))
    print(len(b.rows[0]), len(b.rows[1]))


if __name__ == "__main__":
    main()
