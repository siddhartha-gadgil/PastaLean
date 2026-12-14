# CPython prints "1 1"; a value copy per name prints "0 1".
def main():
    d = {"runs": [{"x": 0}]}
    run = d["runs"][0]
    run["x"] = 1
    print(d["runs"][0]["x"], run["x"])


if __name__ == "__main__":
    main()
