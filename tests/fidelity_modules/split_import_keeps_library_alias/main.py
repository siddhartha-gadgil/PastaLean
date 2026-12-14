# `import math as mt, geo`: only `geo` is a local module, so the alias `mt` must stay bound.
import math as mt, geo


def main():
    widths = [6, 5, 7, 4]
    heights = [6, 10, 3, 8]
    for i in range(len(widths)):
        print(mt.gcd(geo.rect_area(widths[i], heights[i]), widths[i] + heights[i]))


if __name__ == "__main__":
    main()
