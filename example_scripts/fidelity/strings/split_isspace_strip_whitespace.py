# split(), isspace(), lstrip() and rstrip() agree on one whitespace set.
def whitespace_row(code: int) -> str:
    pad = chr(code)
    text = pad + "a" + pad + "b" + pad
    flag = 0
    if pad.isspace():
        flag = 1
    return str(flag) + " " + str(len(text.split())) + " " + str(len(text.lstrip())) + " " + str(len(text.rstrip()))


def main():
    codes = [9, 32, 160, 5760, 8192, 8202, 8232, 8239, 8287, 12288, 8203, 173, 65, 0]
    for i in range(len(codes)):
        print(codes[i], whitespace_row(codes[i]))


if __name__ == "__main__":
    main()
