# A list used as an operand or a branch inside a larger expression, or assigned to a subscript, while a later
# call in the same statement appends to that list: Python reads the list after the append.
from typing import List


def push(a: List[int]) -> List[int]:
    a.append(9)
    return [len(a)]


def size2(a: List[int], b: List[int]) -> int:
    return len(a) * 10 + len(b)


def changed_by_the_test() -> int:
    xs = [1, 2]
    ys = [5]

    def grow(a: List[int]) -> bool:
        a.append(1)
        return len(a) > 2

    return len(xs if grow(xs) else (ys if grow(ys) else []))


def later_call_after_or() -> int:
    xs = [1]
    ys = [2]
    return size2(xs or push(ys), push(xs))


def later_call_after_conditional(c: bool) -> int:
    xs = [1]
    ys = [2]
    return size2(xs if c else push(ys), push(xs))


def later_call_in_target() -> List[int]:
    xs = [1]
    ys = [2]
    out: List[List[int]] = []
    out.append([0])
    out.append([0])
    out.append([0])
    out[len(push(xs))] = xs or push(ys)
    return out[1]


def main():
    print("changed_by_the_test", changed_by_the_test())
    print("later_call_after_or", later_call_after_or())
    for c in [True, False]:
        print("later_call_after_conditional", c, later_call_after_conditional(c))
    print("later_call_in_target", later_call_in_target())


if __name__ == "__main__":
    main()
