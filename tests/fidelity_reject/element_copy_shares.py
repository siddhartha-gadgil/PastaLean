# CPython prints "1": the slice copy of d["runs"] shares its dict with d.
def main():
    d = {"runs": [{"x": 0}]}
    runs = d["runs"][:]
    runs[0]["x"] = 1
    print(d["runs"][0]["x"])


if __name__ == "__main__":
    main()
