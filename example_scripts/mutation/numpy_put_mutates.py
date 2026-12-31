"""`np.put(a, indices, values)` writes into `a` in place: without a declared `mutator` the call was
lowered to a discarded `let _ := …` and the write was lost."""

import numpy as np


def main():
    a = [1.0, 2.0, 3.0, 4.0]
    np.put(a, [0, 2], [9.0, 8.0])
    print(a)


if __name__ == "__main__":
    main()
