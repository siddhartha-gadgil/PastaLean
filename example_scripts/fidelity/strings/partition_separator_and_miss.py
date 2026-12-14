# str.partition: head, separator and tail; a missing separator leaves head = the whole string.
def partition_row(s: str, sep: str) -> str:
    parts = s.partition(sep)
    return parts[0] + "/" + parts[1] + "/" + parts[2]


def main():
    print(partition_row("key=value", "="))
    print(partition_row("novalue", "="))
    print(partition_row("a=b=c", "="))
    print(partition_row("=x", "="))


if __name__ == "__main__":
    main()
