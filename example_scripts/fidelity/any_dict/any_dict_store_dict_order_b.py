# The program of any_dict_store_dict_order_a with every dict's keys in reverse order: both still print in insertion order.
from typing import Any, Dict


def main():
    d: Dict[str, Any] = {"s": "x", "n": 7, "first": {"date": 40, "lime": 30, "fig": 20, "pear": 10}}
    d["k"] = {"banana": 5, "kiwi": 4, "mango": 3, "apple": 2, "zebra": 1}
    print(d["k"])
    print(d)


if __name__ == "__main__":
    main()
