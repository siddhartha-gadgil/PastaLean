# A callee that mutates its list parameter hands the change back to the caller.
def push_twice(buf: list[int], v: int) -> None:
    buf.append(v)
    buf.append(v + 1)


def main():
    for start in [5, 0, 2]:
        data = [start]
        push_twice(data, start + 1)
        print(len(data), data[0], data[1], data[2])


if __name__ == "__main__":
    main()
