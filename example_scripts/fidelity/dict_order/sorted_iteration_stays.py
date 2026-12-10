# Sorted iteration, membership and get with a default do not depend on insertion order and keep working.
def main():
    d = {"b": 2, "c": 3, "a": 1}
    for k in sorted(d):
        print(k, d[k])
    print("a" in d, "z" in d)
    print(d.get("z", -1))


if __name__ == "__main__":
    main()
