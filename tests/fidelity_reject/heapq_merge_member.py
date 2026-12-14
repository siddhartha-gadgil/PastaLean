# heapq.merge is not translated: a strict translation stops with a message that names the member.
from heapq import merge


def main():
    merged = list(merge([1, 4, 7], [2, 3, 9]))
    print(merged)


if __name__ == "__main__":
    main()
