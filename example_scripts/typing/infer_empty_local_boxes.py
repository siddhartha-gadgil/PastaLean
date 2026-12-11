# A LOCAL initialised only from an empty container literal, whose element type inference never
# pins, boxes to PyAny — the same graceful degradation an un-inferrable PARAMETER already gets.
# Without it `let mut out := []` reaches Lean with nothing to pin the element type and instance
# search goes stuck on `PyLen ?a` / `PyIterable ?a`.


# `out` is only ever `[]`; `len`/`print` are the only uses, so nothing determines the element.
def empty_list_len():
    out = []
    return len(out)


# An empty dict iterated and indexed: both key and value box.
def empty_dict_walk():
    out = []
    data = {}
    for k in data:
        out.append(data[k])
    return out


# Two empty lists, one feeding the other.
def copy_empty():
    src = []
    dst = []
    for v in src:
        dst.append(v)
    return dst


# A local whose element IS determined by its uses must keep its concrete type, not be boxed.
def concrete_still_concrete():
    out = []
    for i in range(3):
        out.append(i * 2)
    return out


if __name__ == "__main__":
    print(empty_list_len())
    print(empty_dict_walk())
    print(copy_empty())
    print(concrete_still_concrete())
