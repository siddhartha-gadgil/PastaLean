# Zero-padded format specs on negative numbers keep the sign before the padding.
def invoice_tag(n: int) -> str:
    return f"INV-{n:05d}"


def main():
    values = [-5, 5, -42, 42, 0, -123456, -9999]
    for i in range(len(values)):
        print(values[i], invoice_tag(values[i]))
    n = -42
    print(f"{n:02d}")
    print(f"{n:>05d}")
    print(f"{n:06x}")
    x = -2.5
    print(f"{x:07.2f}")
    y = 2.5
    print(f"{y:07.2f}")


if __name__ == "__main__":
    main()
