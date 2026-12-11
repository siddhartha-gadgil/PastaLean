# A loop that mutates each row in place writes the rows back into the iterated list.
def main():
    image = []
    image.append([1, 0, 1])
    image.append([0, 1, 1])
    for row in image:
        row.reverse()
        for i in range(len(row)):
            row[i] = row[i] + 1
    for row in image:
        print(row[0], row[1], row[2])


if __name__ == "__main__":
    main()
