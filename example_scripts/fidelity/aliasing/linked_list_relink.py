# A linked list is reversed in place, and a node's next is replaced while the old node is changed.
class ListNode:
    def __init__(self, val=0, next=None):
        self.val = val
        self.next = next


def reverse_digits(n: int) -> int:
    c = ListNode(n + 2)
    b = ListNode(n + 1, c)
    a = ListNode(n, b)
    prev = None
    cur = a
    while cur:
        nxt = cur.next
        cur.next = prev
        prev = cur
        cur = nxt
    acc = 0
    while prev:
        acc = acc * 10 + prev.val
        prev = prev.next
    return acc


def relink(n: int) -> int:
    c = ListNode(n + 2)
    b = ListNode(n + 1)
    a = ListNode(n, b)
    old = a.next
    a.next = c
    old.val = 0
    return a.next.val * 10 + old.val


def main():
    for n in [1, 4, 7]:
        print(reverse_digits(n), relink(n))


if __name__ == "__main__":
    main()
