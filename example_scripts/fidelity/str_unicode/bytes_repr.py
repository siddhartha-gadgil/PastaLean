# How a bytes value prints: the b prefix, the quote choice, and escapes for non-ASCII bytes.
def main():
    print("ab".encode())
    print(chr(233).encode("utf-8"))
    print("a'b".encode())
    print("\t".encode())


if __name__ == "__main__":
    main()
