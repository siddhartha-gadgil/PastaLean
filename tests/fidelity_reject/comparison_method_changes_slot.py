# CPython prints "2": the comparison calls Probe.__eq__, which makes rows[1] the list rows[0] holds.
class Probe:
    def __eq__(self, other: list[list[int]]) -> bool:
        other[1] = other[0]
        return False


def main():
    rows = [[0], [1]]
    p = Probe()
    if p == rows:
        print("same")
    log = rows[0]
    log.append(5)
    print(len(rows[1]))


if __name__ == "__main__":
    main()
