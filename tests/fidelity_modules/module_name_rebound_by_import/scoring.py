# Defines a default `score`, then imports the one from `fast`, which replaces it for `best`.
def score(n: int) -> int:
    return -1


from fast import score


def best(xs: list[int]) -> int:
    top = score(xs[0])
    for x in xs:
        if score(x) > top:
            top = score(x)
    return top
