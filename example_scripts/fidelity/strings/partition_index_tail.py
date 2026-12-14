# Indexing the 3-tuple returned by str.partition: item 2 is the whole tail.
def head_and_tail(path: str, reason: str) -> str:
    msg = path + "\x00" + reason
    parts = msg.partition("\x00")
    return parts[0] + "|" + parts[2]


def main():
    paths = ["a.txt", "b/c", "d", "e.log", "f", "g/h", "i", "j.bin"]
    reasons = ["", "denied", "", "missing", "no access", "", "gone", "bad"]
    for i in range(len(paths)):
        print(i, head_and_tail(paths[i], reasons[i]))


if __name__ == "__main__":
    main()
