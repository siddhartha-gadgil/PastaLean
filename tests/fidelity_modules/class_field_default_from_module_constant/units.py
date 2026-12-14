# A module constant, and a class whose field takes it as its default under the same name.
WIDTH = 80


class Box:
    WIDTH: int = WIDTH

    def __init__(self, height: int):
        self.height = height

    def area(self) -> int:
        return self.WIDTH * self.height
