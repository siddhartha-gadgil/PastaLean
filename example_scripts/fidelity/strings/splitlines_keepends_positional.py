# str.splitlines with the keepends flag passed by position.
def main():
    s = "ab\r\ncd\ref\ngh"
    kept = s.splitlines(True)
    print(len(kept), len(kept[0]), len(kept[1]), len(kept[2]), len(kept[3]))
    parts = s.splitlines(False)
    print(len(parts), parts[0], parts[3])


if __name__ == "__main__":
    main()
