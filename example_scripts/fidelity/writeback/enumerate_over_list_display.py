# Changing the element of an enumerate loop over a list display is seen inside the loop only.
def main():
    for i, e in enumerate([[1], [2]]):
        e.append(i)
        print(len(e), sum(e))


if __name__ == "__main__":
    main()
