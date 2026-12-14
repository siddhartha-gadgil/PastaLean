# A call that receives None is stored into an Any-annotated dict.
from typing import Any, Optional


def label(v: Optional[str]) -> str:
    if v is None:
        return "none"
    return "some"


def build(n: int) -> str:
    d: Any = {}
    d["label"] = label(None)
    d["count"] = n
    return str(d["label"]) + " " + str(d["count"])


def main():
    for n in range(3):
        print(n, build(n))


if __name__ == "__main__":
    main()
