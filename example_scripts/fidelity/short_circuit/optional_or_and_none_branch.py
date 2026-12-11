# An `or` whose first operand may be None, and a conditional expression with a `None` branch, each with a call
# that appends to a list in the part Python may skip: both translate and give CPython's values.
from typing import Dict, List


def fill(log: List[int], k: int) -> int:
    log.append(k)
    return k * 10


def price_value(prices: Dict[str, int], log: List[int], name: str) -> int:
    v = prices.get(name) or fill(log, len(name))
    return v


def price_return(prices: Dict[str, int], log: List[int], name: str) -> int:
    return prices.get(name) or fill(log, len(name))


def main():
    prices: Dict[str, int] = {"tea": 7, "jam": 8}
    log: List[int] = []
    print("price_value", price_value(prices, log, "ab"))
    print("price_value", price_value(prices, log, "tea"))
    print("price_return", price_return(prices, log, "abcd"))
    print("price_return", price_return(prices, log, "jam"))
    for skip in [True, False]:
        print("none_branch", skip, None if skip else fill(log, 6))


if __name__ == "__main__":
    main()
