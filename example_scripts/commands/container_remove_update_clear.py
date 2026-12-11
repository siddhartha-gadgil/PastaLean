# `remove`, `update` and `clear` are shared method names: the receiver's type, not the name,
# must pick the runtime function. List `remove` and set `update`/`clear` used to lower to the
# set/dict function and fail to elaborate.
def list_remove() -> int:
    xs = [1, 2, 3, 2]
    xs.remove(2)
    ys = ["a", "b", "a"]
    ys.remove("a")
    xs.clear()
    return len(xs) + len(ys)


def set_remove_update_clear() -> int:
    s = {1, 2, 3}
    s.remove(2)
    s.update({4, 5})
    total = len(s)
    s.clear()
    return total + len(s)


def dict_update_clear() -> int:
    d = {"a": 1}
    d.update({"b": 2, "a": 9})
    total = d["a"] + d["b"] + len(d)
    d.clear()
    return total + len(d)


def main():
    print(list_remove())
    print(set_remove_update_clear())
    print(dict_update_clear())


if __name__ == "__main__":
    main()
