# Graph two-coloring by depth-first search with the recursive call in the right operand of and: it runs only on
# uncolored neighbors, so the search ends.
from typing import List


def is_bipartite(n: int, graph: List[List[int]]) -> bool:
    color = [0] * n

    def dfs(i: int, c: int) -> bool:
        color[i] = c
        for j in graph[i]:
            if color[j] == c:
                return False
            if color[j] == 0 and not dfs(j, -c):
                return False
        return True

    return all(color[i] != 0 or dfs(i, 1) for i in range(n))


def main():
    print(is_bipartite(4, [[1, 3], [0, 2], [1, 3], [0, 2]]))
    print(is_bipartite(3, [[1, 2], [0, 2], [0, 1]]))
    print(is_bipartite(4, [[1], [0, 2], [1, 3], [2]]))


if __name__ == "__main__":
    main()
