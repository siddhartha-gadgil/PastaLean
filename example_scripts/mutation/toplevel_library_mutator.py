"""A TOP-LEVEL block whose only mutation is a library mutator. The block has to be threaded as
state; before, no `mutated_names` was stamped, the block could not be translated at all and the
statements after it read a stale `h`."""

import heapq

h = [9]
for i in range(3):
    heapq.heappush(h, 3 - i)


def main():
    print(h)


if __name__ == "__main__":
    main()
