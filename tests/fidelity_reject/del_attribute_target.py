# `del obj.attr` is rejected with a message instead of silently doing nothing.
class Box:
    def __init__(self, item: int):
        self.item = item


def main():
    box = Box(1)
    del box.item
    print("deleted")


if __name__ == "__main__":
    main()
