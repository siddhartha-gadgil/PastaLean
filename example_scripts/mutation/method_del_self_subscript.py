"""`del self.q[i]` — a delete whose container is an attribute, not a plain name. It used to lower
to `let _ := ()`, losing the write even inside the method."""


class Queue:
    def __init__(self):
        self.q = [1, 2, 3]
        self.d = {"a": 1, "b": 2}

    def popfront(self):
        del self.q[0]

    def drop(self, k):
        del self.d[k]


def main():
    q = Queue()
    q.popfront()
    q.drop("a")
    print(q.q)
    print(q.d)


if __name__ == "__main__":
    main()
