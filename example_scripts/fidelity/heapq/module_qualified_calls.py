# heapq called through the module name (import heapq) behaves as the names imported from it do.
import heapq


def main():
    h = [9, 7, 2, 1]
    heapq.heapify(h)
    print(h)
    first = heapq.heappop(h)
    print(first, h)
    heapq.heappush(h, 5)
    print(h)
    top = heapq.heapreplace(h, 0)
    print(top, h)
    kept = heapq.heappushpop(h, 8)
    print(kept, h)
    print(heapq.nlargest(2, h), heapq.nsmallest(2, h))


if __name__ == "__main__":
    main()
