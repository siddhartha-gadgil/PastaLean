# `isqrt` comes from a library, `rect_area` from a local module; both bindings must survive.
from math import isqrt

from geo import rect_area


def main():
    widths = [6, 5, 7, 12]
    heights = [6, 20, 7, 13]
    for i in range(len(widths)):
        print(isqrt(rect_area(widths[i], heights[i])))


if __name__ == "__main__":
    main()
