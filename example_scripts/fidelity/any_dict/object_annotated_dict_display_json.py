# A dict display of mixed values held under an object annotation serializes with all its pairs.
import json


def read(p: object) -> str:
    return json.dumps(p)


def render(n: int) -> str:
    d: object = {"name": "n" + str(n), "count": n, "tags": ["t", str(n)], "a": {"b": n + 1}, "note": None}
    return read(d)


def main():
    for n in range(4):
        print(n, render(n))


if __name__ == "__main__":
    main()
