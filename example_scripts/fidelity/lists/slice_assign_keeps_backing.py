# A list built with append, sliced into a new variable whose items are then copied into a result list.
def first_tail(n: int) -> list[int]:
    sieve = []
    for i in range(n):
        sieve.append(i)
    head = sieve[2 : len(sieve)]
    out = []
    for h in head:
        out.append(h)
    return out


def main():
    print(first_tail(6))
    print(first_tail(2))
    print(first_tail(0))


if __name__ == "__main__":
    main()
