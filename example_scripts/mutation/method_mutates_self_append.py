"""A method mutating `self.X` through an in-place method call, the commonest OO idiom in the
target domain. The mutation used to be dropped: the method was classified non-mutating and the
caller emitted `let _ := Stack.push s 7`."""


class Stack:
    def __init__(self):
        self.q = [0]

    def push(self, v):
        self.q.append(v)

    def extend_all(self, vs):
        for v in vs:
            self.q.append(v)


def main():
    s = Stack()
    s.push(7)
    s.extend_all([8, 9])
    print(s.q)


if __name__ == "__main__":
    main()
