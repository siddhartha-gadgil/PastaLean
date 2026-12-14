# heapq on class instances ordered by __lt__ on one field. Instances with equal priority compare as
# equal, and heapq moves them as it moves any element, so the order they come out in follows the
# heap layout, not the order they were added in.
from typing import List
from heapq import heapify, heappop, heappush


class Job:
    def __init__(self, prio: int, name: str):
        self.prio = prio
        self.name = name

    def __lt__(self, other: "Job") -> bool:
        return self.prio < other.prio


def names(jobs: List[Job]) -> str:
    out = ""
    for j in jobs:
        out = out + j.name
    return out


def pop_order(jobs: List[Job]) -> str:
    h = list(jobs)
    out = ""
    while h:
        j = heappop(h)
        out = out + j.name
    return out


def main():
    jobs = [Job(2, "a"), Job(1, "b"), Job(1, "c"), Job(2, "d"), Job(1, "e")]
    heapify(jobs)
    print(names(jobs))
    print(pop_order(jobs))
    pushed: List[Job] = []
    for j in [Job(2, "a"), Job(1, "b"), Job(1, "c"), Job(2, "d"), Job(1, "e")]:
        heappush(pushed, j)
    print(names(pushed))
    print(pop_order(pushed))
    same: List[Job] = []
    for name in ["p", "q", "r", "s"]:
        heappush(same, Job(0, name))
    print(names(same))
    print(pop_order(same))


if __name__ == "__main__":
    main()
