# print and json.dumps show a dict in insertion order.
import json


def main():
    d = {"b": 2, "a": 1}
    print(d)
    print(json.dumps(d))
    d["c"] = 3
    print(json.dumps(d))


if __name__ == "__main__":
    main()
