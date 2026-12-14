# A top-level function named set, which nothing refers to, does not affect a set comprehension, even when
# its element calls a nested helper that appends to a captured list.
def set(xs: list[int]) -> list[int]:
    return [9]


def visit_all(n: int) -> list[int]:
    seen: list[int] = []

    def visit(i: int) -> int:
        seen.append(i)
        return i * 2

    return sorted({visit(i) for i in range(n)})


def main():
    print(visit_all(3))
    print(visit_all(0))


if __name__ == "__main__":
    main()
