"""numpy demo for the FFI: arrays stay inside, only plain Python values cross the boundary."""

import numpy as np


def dot_product(xs: list[float], ys: list[float]) -> float:
    return np.dot(xs, ys)


def elementwise_mean(a: list[list[float]], w: list[list[float]]) -> float:
    return np.mean(np.multiply(a, w))


def gram_corner(a: list[list[float]]) -> float:
    gram = np.matmul(a, np.transpose(a))
    return gram[0][0]


def identity_trace(n: int) -> float:
    return np.trace(np.eye(n))


def peak_index(xs: list[float]) -> int:
    return np.argmax(xs)


def first_column(a: list[list[float]]) -> list[float]:
    return list(np.transpose(a)[0])
