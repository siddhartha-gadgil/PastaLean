# `pick` imports `g` and then defines its own `g`, so the later definition is the one it calls.
def pick(n: int) -> int:
    from quick import g

    def g(k: int) -> int:
        return k * 3

    return g(n)
